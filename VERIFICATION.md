# Verification

The lightweight inventory and contract check runs without Lean or Docker:

```sh
python3 verification/check.py
```

For the ordinary build, exact-type consumers and 46 transitive axiom reports:

```sh
bash scripts/verify.sh
```

For the two sandboxed Comparator suites and both kernels:

```sh
bash scripts/verify-comparator.sh
```

Use Lean 4.35.0 on Linux x86-64. The comparator wrapper requires Python 3.11
or later, Docker and permission to create nested user namespaces. It first
builds the ordinary project, verifies actual public dependency revisions,
then runs the unmodified bundled Comparator in a network-free container.
Bubblewrap supplies the inner sandbox. Each suite has a 45-minute timeout.

The two configurations allow only `propext`, `Classical.choice` and
`Quot.sound`. Challenge placeholders are isolated in the designated
Challenge.lean files. Solutions import the production library.
Comparator checks exact exported statements, dependencies, permitted axioms
and kernel acceptance. The auxiliary configuration also compares two explicit
weight definitions. The source ledger records all 46 signatures.
The lexical inventory check supports source identity without kernel execution.

Comparator logs default to `.lake/comparator-evidence`. Set
`PADIC_COMPARATOR_CPUS` to an integer from 1 through 4 to control resource use.
The default is two. The ordinary verification wrapper writes its axiom log
under `.lake/release-verification`.

[Results and historical evidence](VERIFICATION_REPORT.md) ·
[Exact statement ledger](verification/statements.json) ·
[Source identifier and pins](verification/source.json)
