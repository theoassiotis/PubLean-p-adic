import LeanPadic.Infinite.ParameterContinuity
#print axioms PadicHua.tendsto_randomEntry_of_tail_bot
#print axioms PadicHua.tendsto_ergodicLaw_of_tail_bot
#print axioms PadicHua.continuousAt_ergodicLaw_of_tail_bot
#check PadicHua.tendsto_randomEntry_of_tail_bot
#check PadicHua.continuousAt_ergodicLaw_of_tail_bot
open MeasureTheory Filter Topology
example (p : ℕ) [Fact p.Prime] (K : ℕ → PadicHua.Delta) (k : PadicHua.Delta)
    (hK : Tendsto K atTop (𝓝 k)) (hk : PadicHua.tailExponent k = ⊥) (ω : PadicHua.Noise p) :
    Tendsto (fun n => PadicHua.randomEntry p (K n) ω) atTop (𝓝 (PadicHua.randomEntry p k ω)) :=
  PadicHua.tendsto_randomEntry_of_tail_bot p K k hK hk ω
example (K : ℕ → PadicHua.Delta) (k : PadicHua.Delta)
    (hK : Tendsto K atTop (𝓝 k)) (hk : PadicHua.tailExponent k = ⊥) :
    Tendsto (β := ProbabilityMeasure (PadicHua.InfMat 2))
      (fun n => ⟨PadicHua.ergodicLaw 2 (K n), inferInstance⟩) atTop
      (𝓝 (⟨PadicHua.ergodicLaw 2 k, inferInstance⟩ : ProbabilityMeasure (PadicHua.InfMat 2))) :=
  PadicHua.tendsto_ergodicLaw_of_tail_bot 2 K k hK hk
example (p : ℕ) [Fact p.Prime] :
    ContinuousAt (Y := ProbabilityMeasure (PadicHua.InfMat p))
      (fun l : PadicHua.Delta => ⟨PadicHua.ergodicLaw p l, inferInstance⟩)
      (⟨fun _ => ⊥, fun _ _ _ => le_rfl⟩ : PadicHua.Delta) := by
  apply PadicHua.continuousAt_ergodicLaw_of_tail_bot
  simp [PadicHua.tailExponent]
