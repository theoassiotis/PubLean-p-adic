# Infinite p-adic random matrices and Hua measures

Lean 4 formalisation of *Infinite p-adic random matrices and ergodic
decomposition of p-adic Hua measures*, arXiv:2009.04762v2 (27 July 2021).

The library constructs finite and infinite p-adic Hua probabilities, classifies
ergodic invariant probability measures, proves the unique Hua decomposition,
and identifies its partition law through Markov chains and Hall–Littlewood
principal specializations. The field is ℚₚ, with p prime and Hua parameter s > −1.

The main exports include `PadicHua.classification`,
`PadicHua.finiteHuaConsistency`, `PadicHua.infiniteHuaExistsUnique`,
`PadicHua.decompositionExistsUnique`, `PadicHua.theorem18`, and
`PadicHua.hallLittlewood_identification`. Import `LeanPadic`.

Install the pinned Lean toolchain, then run:

```sh
lake exe cache get
lake build
python3 verification/check.py
```

For compiled statement consumers, axiom checks and sandboxed comparators:

```sh
bash scripts/verify.sh
bash scripts/verify-comparator.sh
```

The comparator script requires Linux, Python 3.11 or later and Docker with
nested user namespaces. It uses Lean 4.35.0 Comparator, Bubblewrap,
and both Lean's kernel and lean4lean. Its default CPU limit is two.

[Correspondence and coverage](CORRESPONDENCE.md) ·
[Corrections and proof differences](CORRECTIONS.md) ·
[Verification commands](VERIFICATION.md) ·
[Verification results](VERIFICATION_REPORT.md) ·
[Dependencies](DEPENDENCIES.md)

Distributed under the [Apache License 2.0](LICENSE).
[Paper](https://arxiv.org/abs/2009.04762v2)
