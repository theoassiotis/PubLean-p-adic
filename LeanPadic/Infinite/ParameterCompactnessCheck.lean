import LeanPadic.Infinite.ParameterCompactness
#print axioms PadicHua.isCompact_parameterTopSublevel
#print axioms PadicHua.isClosedEmbedding_ergodicLaw_parameterTopSublevel
#print axioms PadicHua.tendsto_parameter_of_tendsto_ergodicLaw_of_bounded
#check PadicHua.tendsto_parameter_of_tendsto_ergodicLaw_of_eventually_bounded
open MeasureTheory Filter Topology
example (b : ℤ) : IsCompact {k : PadicHua.Delta | k.val 0 ≤ (b : PadicHua.Exponent)} :=
  PadicHua.isCompact_parameterTopSublevel b
example : IsCompact {k : PadicHua.Delta | k.val 0 ≤ ((-7 : ℤ) : PadicHua.Exponent)} :=
  PadicHua.isCompact_parameterTopSublevel (-7)
example (K : ℕ → PadicHua.Delta) (k : PadicHua.Delta) (b : ℤ)
    (hbound : ∀ᶠ n in atTop, (K n).val 0 ≤ (b : PadicHua.Exponent))
    (hlaw : Tendsto (β := ProbabilityMeasure (PadicHua.InfMat 2))
      (fun n => (⟨PadicHua.ergodicLaw 2 (K n), inferInstance⟩ : ProbabilityMeasure (PadicHua.InfMat 2)))
      atTop (𝓝 (⟨PadicHua.ergodicLaw 2 k, inferInstance⟩ : ProbabilityMeasure (PadicHua.InfMat 2)))) :
    Tendsto K atTop (𝓝 k) := PadicHua.tendsto_parameter_of_tendsto_ergodicLaw_of_bounded 2 K k b hbound hlaw
example (b : ℤ) :
    (⟨fun _ => ⊥, fun _ _ _ => le_rfl⟩ : PadicHua.Delta) ∈ PadicHua.parameterTopSublevel b := by
  change (⊥ : PadicHua.Exponent) ≤ (b : PadicHua.Exponent)
  exact bot_le
