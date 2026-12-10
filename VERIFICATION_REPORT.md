# Verification report

The snapshot identifier and complete dependency pins are recorded in
[verification/source.json](verification/source.json). Source identity is
represented by a manifest of executable Lean token hashes.

## Clean Cloud compilation · 10 December 2026

The tested source commit is `8fa8434a78727f8d4c72388caeb496ffa0b3111e`.
A fresh isolated checkout began at `3d5e96c040397468059bceb12fdef611ac508d04`
with no project build directory. Only public dependency artifacts were reused,
in isolated copies checked against all nine locked source revisions. The
initial ordinary build passed all **3,427 jobs** on Debian GNU/Linux 13,
Linux x86-64, using Lean 4.35.0 and compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with two build threads.

The initial `bash scripts/verify.sh` invocation exited 1 after that successful
build because the statement consumer imported solution modules absent from the
default target. The wrapper now explicitly builds `LeanPadic.Draft.Statements`,
`PadicComparator.Solution` and `PadicComparator.Appendix.Solution` first.
After fast-forwarding to the tested commit, the wrapper exited 0. Its
statement-dependency build passed 3,429 jobs, the exact-type consumer compiled,
and all 46 required comparator-target axiom reports satisfied the standard
three-axiom policy. Fourteen additional bundled `*Check.lean` modules also
compiled successfully using the command recorded in the evidence.

Every one of the 166 library/interface modules and both solution modules was
compiled from the uploaded source, with the separate verification consumer
accepted by ordinary Lean compilation. The two intentional challenge files
were outside these compilation checks. All Lean source files, mathematical
statements, definitions, proofs and dependency pins match the reviewed source.
The only functional change is the wrapper's explicit dependency build step.

[Build record and commands](verification/evidence/cloud-build-2026-12-10.json) ·
[Successful verification](verification/evidence/cloud-verification-2026-12-10.txt) ·
[Additional modules](verification/evidence/cloud-additional-2026-12-10.txt) ·
[Initial invocation](verification/evidence/cloud-initial-2026-12-10.txt)

The file inventory, source contracts and historical-evidence correspondence
were checked. The initial log replaces absolute checkout and toolchain prefixes
with `<checkout>` and `<lean>`; its original and published hashes are recorded.
This run establishes compilation and the stated axiom checks. Source agreement
with the paper relies on the correspondence work and historical checks below.
Comparator, independent kernel and proof-export replay were not rerun.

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

The uncompiled-package qualification in the historical source-binding record
describes its original packaging state. The Cloud compilation above supplies
the later evidence.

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

These December 6 packaging checks preceded the clean Cloud compilation
recorded above. The historical Comparator and independent kernel results
apply through the preserved source binding. The December 10 compilation
also covers the relocated source, verification consumer and repaired wrapper.

[Reproduction](VERIFICATION.md) · [Coverage](CORRESPONDENCE.md)
