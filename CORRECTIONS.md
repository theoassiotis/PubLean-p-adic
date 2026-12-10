# Corrections and proof differences

All locations refer to arXiv:2009.04762v2. These changes support the same
main Hua decomposition and Hall–Littlewood law in the square-matrix domain.

## Printed errors

| ID and source | Printed issue | Correct formulation and justification | Lean implementation and effect |
| --- | --- | --- | --- |
| E1 · Lemma 3.2 proof, p. 11 | The inner sum over j ≥ i repeats mᵢ. | Use mⱼ. Each tail sum counts parts at least i. | `lemma32_partition_identity` in [Identity](LeanPadic/Partition/Identity.lean). It supplies the intended partition energy identity. |
| E2 · Theorem 3.4 proof, p. 13, negative path | Initial factor and multiplicity indices disagree with the transitions. | For bᵢ = #{j : kⱼ < −i}, use initial factor (q;q)ᵦ₀², denominator indexed by l₋₁,l₋₂,…, and squared-tail sum from i = 1. At N = 1, k = (−1), the first transition is 1 − q. | `negative_markov_path_product` and `integerSpectrum_negative_path_product` in [NegativePath](LeanPadic/Partition/NegativePath.lean). This gives the intended negative sampling branch. |
| E3 · Appendix before Proposition 4.1, p. 18 | Zero-padded finite orbitals are described as invariant under the infinite group. | They are invariant under their supporting finite block. A larger block swap moves a nonzero dimension-one orbital outside its support. | `paddedFiniteOrbitalMeasure_map_action` in [OrbitalConvergence](LeanPadic/Infinite/OrbitalConvergence.lean). Infinite-law invariance is established separately. |
| E4 · Proposition 4.1, pp. 18–19, (14)–(15) | k is bound while convergence is to an unrelated μ. | Fix μₖ as weak limit and use the same k for coordinate convergence. Both implications then describe one limiting parameter and law. | `tendsto_paddedFiniteOrbitalMeasure_iff` in [OrbitalConvergenceReverse](LeanPadic/Infinite/OrbitalConvergenceReverse.lean). An arbitrary unnamed weak limit is outside this exported criterion. |
| E5 · Theorem 3.4 proof, p. 13, positive path | The denominator omits the gap at zero. | For Aᵢ = #{j : kⱼ ≥ i}, A₀ − A₁ = l₀ requires the product to begin at i = 0. At N = 1, k = (0), the transition is 1 − a; the printed expression gives (1 − q)(1 − a). | `finiteJointColumnInitialWeight_source34` in [JointColumns](LeanPadic/FiniteHua/JointColumns.lean). The joint law retains the zero gap. |
| E6 · Proposition 3.8 proof, p. 16 | The initial law prints (q;q)₂ₙ instead of (a;q)₂ₙ in the denominator. | Use the law from Theorem 3.4. At p = 2, s = 1, N = x = 1, the printed mass is 1 and the correct mass is 4/7. The positive infinite a-product provides the uniform bound. | `finiteTildeWeight` and `finiteTildeWeight_le_gaussian` in [NegativeLimit](LeanPadic/FiniteHua/NegativeLimit.lean). Concentration follows with the correct estimate. |
| E7 · Lemma 3.10 proof, p. 17 | Wording excludes possible zero and bottom tail entries. | The remaining coordinates after the stabilized positive prefix are nonpositive. Zeros and bottom remain permitted. | `finite_spectrum_prefix_stable` in [Stability](LeanPadic/Partition/Stability.lean). The conclusion holds on the full extended domain. |

## Alternative proof and citation

A1 · Proposition 1.5, p. 5, cites [36], the unitary-group paper, while [38]
is the p-adic Hua paper. The proof here directly evaluates corner fibers
using rectangular gamma and radial Haar integration.
`PadicHua.finiteHuaConsistency` in
[CornerConsistency](LeanPadic/FiniteHua/CornerConsistency.lean) proves the
same equality. It requires no external consistency theorem.

A2 · The bounded-Borel mixture formula is obtained from the setwise identity
using `isDecomposition_iff_boundedBorel` in
[BorelMixture](LeanPadic/Infinite/BorelMixture.lean). The concrete selector
and recovered parameters provide classification and uniqueness.

## Limitations of formalised scope

L1 · Remark 1.11, p. 7. The two largest-part CDF product identities are
absent. The partition atom law alone does not establish them.

L2 · Remark 3.6, p. 14. Numerical normalizations follow, while a generic
terminating hypergeometric identity and the separate tilde-law specialization
are absent.

L3 · Proposition 4.1 proof, pp. 18–19. Arbitrary weak convergence provides a
spectral bound, without a separate exported identification of its unnamed limit.

L4 · Remark 1.9 and §1.6, pp. 7–9. General local fields, symmetric matrices
and dynamics are outside this formalisation. In the symmetric discussion,
the prose names the rational group while the displayed action and cited
theorem use the integral group. The cited symmetric theorem assumes a
non-dyadic field. The square-matrix results do not depend on that discussion.

[Paper](https://arxiv.org/pdf/2009.04762v2) · [Coverage](CORRESPONDENCE.md)
