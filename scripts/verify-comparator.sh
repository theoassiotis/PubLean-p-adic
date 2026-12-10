#!/usr/bin/env bash
# Linux x86_64 with Docker and a local, isolated build tree.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$root"
out=$(realpath -m -- "${1:-.lake/comparator-evidence}")
mkdir -p "$out"
image=${PADIC_COMPARATOR_IMAGE:-padic-comparator-local:trixie}
jobs=${PADIC_COMPARATOR_CPUS:-2}
[[ $jobs =~ ^[1-4]$ ]] || { echo "CPU count must be 1–4" >&2; exit 2; }
lean_prefix=$(realpath -- "$(lean --print-prefix)")
expected_compiler=eb6cafb7290e8bd5f2937522d8d804f58f02bafc
lean_version=$("$lean_prefix/bin/lean" --version)
[[ $lean_version == *"$expected_compiler"* ]] || {
  echo "Expected pinned Lean compiler $expected_compiler" >&2; exit 2;
}

export PATH="$lean_prefix/bin:$PATH"
export LEAN_NUM_THREADS="$jobs"
# Build on the host first so the container can run without network access.
{
  printf '%s\n' "$lean_version"
  lake --version
  cat verification/source.json
  sha256sum lean-toolchain lake-manifest.json lakefile.toml comparators/comparator*.json
  sha256sum scripts/verify-comparator.sh comparators/Dockerfile
  sha256sum comparators/PadicComparator/{Challenge,Solution}.lean comparators/PadicComparator/Appendix/{Challenge,Solution}.lean
} > "$out/provenance.log"
python3 verification/check.py
lake build 2>&1 | tee "$out/ordinary-build.log"

python3 - <<'PY' >> "$out/provenance.log"
import json
import subprocess
with open("lake-manifest.json") as stream:
    manifest = json.load(stream)
for package in manifest["packages"]:
    path = ".lake/packages/" + package["name"]
    revision = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    clean = subprocess.check_output(["git", "-C", path, "status", "--porcelain", "--untracked-files=no"], text=True)
    if revision != package["rev"] or clean:
        raise SystemExit(f"Dependency source differs from pin: {package['name']}")
    print(package["name"], revision, package["url"])
PY

docker build --tag "$image" --file comparators/Dockerfile comparators 2>&1 | tee "$out/image-build.log"
docker image inspect --format '{{.Id}}' "$image" >> "$out/provenance.log"
security=(--security-opt seccomp=unconfined --security-opt systempaths=unconfined)
if docker info --format '{{json .SecurityOptions}}' | grep -q apparmor; then
  security+=(--security-opt apparmor=unconfined)
fi

failed=0
for config in comparators/comparator.json comparators/comparator-appendix.json; do
  label=$(basename -- "${config%.json}")
  # The outer container has no credentials or network. Lake uses its own
  # unmodified Bubblewrap sandbox for dependency resolution, builds, exports
  # and kernels. The outer security options enable the nested namespaces.
  set +e
  docker run --rm --network none "${security[@]}" --user "$(id -u):$(id -g)" \
    --mount "type=bind,src=$root,dst=$root" \
    --mount "type=bind,src=$lean_prefix,dst=/opt/lean,readonly" \
    --workdir "$root" "$image" sh -ec '
      export PATH=/opt/lean/bin:$PATH
      cpus=$(python3 -c "import os,sys; print(\",\".join(map(str, sorted(os.sched_getaffinity(0))[:int(sys.argv[1])])))" "$1")
      printf "Sandboxed Lake Comparator on CPUs %s\n" "$cpus"
      bwrap --version
      dpkg-query -W bubblewrap git ca-certificates python3 zstd
      exec timeout 45m taskset -c "$cpus" lake comparator --config "$2"
    ' sh "$jobs" "$config" 2>&1 | tee "$out/$label.log"
  status=${PIPESTATUS[0]}
  set -e
  printf '%s exit=%s\n' "$config" "$status" | tee "$out/$label.status"
  if [[ $status != 0 ]] || ! grep -Fxq 'Your solution is okay!' "$out/$label.log" ||
     ! grep -Fxq 'Lean default kernel accepts the solution' "$out/$label.log" ||
     ! grep -Fxq 'lean4lean kernel accepts the solution' "$out/$label.log"; then
    failed=1
  fi
done
exit "$failed"
