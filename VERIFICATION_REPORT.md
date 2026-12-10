# Verification report

The snapshot identifier and complete dependency pins are recorded in
[verification/source.json](verification/source.json). Source identity is
represented by a manifest of executable Lean token hashes.

## Historical checks · 5 December 2026

The ordinary project build passed 3,427 jobs with exit 0 on Linux x86-64,
Lean 4.35.0 and the pinned Mathlib revision.
[Build log](verification/evidence/clean-build.txt)

Both actual sandboxed Comparator configurations exited 0. The main suite
matched 31 statements, and the auxiliary suite matched 15 statements and two
explicit weight definitions. Each accepted only the three standard permitted
axioms. Lean's default kernel accepted both solution exports. The independent
lean4lean implementation accepted 55,073 declarations for the main suite and
53,372 for the auxiliary suite. These counts include transitive dependencies.
[Main evidence](verification/evidence/main-comparator.txt) ·
[Auxiliary evidence](verification/evidence/auxiliary-comparator.txt)

The clean wrapper returned 0. An earlier wrapper returned 2 after both suites
succeeded because its shell script was edited during execution. The completed
clean rerun supplies the successful launcher verdict. Experimental kernels
exercised only on a toy example are outside these paper verification results.
[Final launcher status](verification/evidence/launcher-status.txt) ·
[Launcher history](verification/evidence/launcher-history.txt)

## Earlier source checks · 16 November 2026

The preserved transitive axiom log contains 183 reports, each using only
the three standard permitted axioms. Sequential ordinary Lean kernel replay
passed 151 modules. The archived source manifest was compared against all
166 included production/interface Lean files before transferring this
evidence. These checks are distinct from the later Comparator and independent
lean4lean runs.
[Axiom reports](verification/evidence/axioms.txt) ·
[Ordinary kernel replay](verification/evidence/kernel-replay.txt)

## Source binding

All 170 mathematical and comparator Lean files have identical executable
tokens to the historical checked inputs. The toolchain, dependency lockfile
and comparator configurations agree byte for byte. Comparator module names
are retained under a package-relative source directory.
[Source binding](verification/evidence/source-binding.json)

Selected historical build and comparator logs are included verbatim.
One non-mathematical revision line is omitted from the launcher history.
The archival record gives original and published hashes and describes this
redaction. Other raw development evidence is outside the package.
[Evidence hashes](verification/evidence/archival-hashes.json)

## Packaging checks · 6 December 2026

Lightweight checks covered source-token preservation, local import resolution,
fixed public dependency revisions, the exact file inventory and hashes,
documentation links, isolated challenge placeholders, and public content.
The verification scripts passed shell syntax checks. These checks require
no proof replay.

The relocated package has no fresh clean-build, Comparator or kernel-replay
result. Historical results apply to the preserved executable source through
the recorded binding. The added verification consumer and adapted launch
scripts have only the preparation checks described above.

[Reproduction](VERIFICATION.md) · [Coverage](CORRESPONDENCE.md)
