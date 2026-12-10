"""Check the p-adic Hua source inventory and verification interfaces."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test

if not __debug__:
    raise SystemExit("Run Python without optimization.")
ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def load(path):
    return json.loads((ROOT / path).read_text())

def validate():
    self_test()
    expected = {}
    for line in (ROOT / "verification/files.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        assert re.fullmatch("[0-9a-f]{64}", digest), name
        path = ROOT / name
        assert path.resolve().is_relative_to(ROOT), name
        assert path.is_file() and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        assert name not in expected, name
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
              if p.is_file() and not any(part in {".lake", ".git", "__pycache__"}
              for part in p.relative_to(ROOT).parts)}
    assert actual == set(expected) | {"verification/files.sha256"}, sorted(actual ^ (set(expected) | {"verification/files.sha256"}))
    assert not (ROOT / ".github").exists()
    contracts = load("verification/lean-sources.json")
    assert set(contracts) == {p for p in actual if p.endswith(".lean")}
    for rel, info in contracts.items():
        assert token_hash((ROOT / rel).read_text()) == info["executable_token_sha256"], rel
    holes = {}
    for rel in contracts:
        words = [text for kind, text in spans((ROOT / rel).read_text())
                 if kind == "identifier" and text in {"sorry", "admit", "axiom"}]
        if words:
            holes[rel] = words
    assert holes == {
        "comparators/PadicComparator/Challenge.lean": ["sorry"] * 31,
        "comparators/PadicComparator/Appendix/Challenge.lean": ["sorry"] * 15}, holes
    lock = load("lake-manifest.json")
    packages = lock["packages"]
    assert all(p["type"] == "git" and re.fullmatch("[0-9a-f]{40}", p["rev"])
               and p["url"].split("/")[3] in {"leanprover", "leanprover-community"}
               for p in packages)
    source = load("verification/source.json")
    assert source["external_packages"] == [
        {key: p[key] for key in ["name", "url", "rev"]} for p in packages]
    assert (ROOT / "lean-toolchain").read_text().strip() == source["lean"]
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    assert config["defaultTargets"] == ["LeanPadic"]
    comp = next(x for x in config["lean_lib"] if x["name"] == "PadicComparator")
    assert comp["srcDir"] == "comparators"
    ledger = load("verification/statements.json")["statements"]
    assert len(ledger) == 46
    names = {s["declaration"] for s in ledger}
    selected = set()
    for filename in ["comparator.json", "comparator-appendix.json"]:
        c = load("comparators/" + filename)
        assert set(c["permitted_axioms"]) == ALLOWED_AXIOMS
        assert c["external_kernels"] == {"lean4lean": ["lean4lean", "--import"]}
        selected.update(c["theorem_names"])
    assert selected == names
    for item in ledger:
        short = item["declaration"].rsplit(".", 1)[1]
        for role in ["challenge", "solution"]:
            text = (ROOT / item[role]).read_text()
            start = re.search(r"(?m)^theorem " + re.escape(short) + r"\b", text).start()
            stop = text.index(":=", start)
            assert token_hash(text[start:stop].rstrip()) == item["signature_token_sha256"], (role, short)
    print(f"Inventory passed: {len(actual)} payload files, {len(contracts)} Lean files.")
    print("46 exact source signatures and isolated challenge placeholders checked.")
    print("All external dependency pins and comparator settings checked.")

def axiom_log(path):
    text = Path(path).read_text()
    needed = {s["declaration"] for s in load("verification/statements.json")["statements"]}
    found = set()
    for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S):
        axioms = {x.strip() for x in raw.split(",") if x.strip()}
        assert axioms <= ALLOWED_AXIOMS, (name, axioms)
        found.add(name)
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        found.add(name)
    assert needed <= found, sorted(needed - found)
    print("All 46 required transitive axiom reports satisfy the policy.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--axiom-log")
    args = parser.parse_args()
    validate()
    if args.axiom_log:
        axiom_log(args.axiom_log)
