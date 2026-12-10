import LeanPadic.Infinite.FiniteTailContinuity
#print axioms PadicHua.rankOneNoiseBlock_indep_erase
#print axioms PadicHua.noiseLaw_map_rankOneNoiseBlock
#print axioms PadicHua.randomEntry_split_equal_coefficient_block
#print axioms PadicHua.eventually_ergodicLaw_corner_uniform_event_finite_tail
#print axioms PadicHua.tendsto_ergodicLaw_of_finite_tail
#print axioms PadicHua.continuous_ergodicLaw
#check PadicHua.continuous_ergodicLaw
open MeasureTheory Filter Topology
example (p : ℕ) [Fact p.Prime] :
    Continuous (Y := ProbabilityMeasure (PadicHua.InfMat p))
      (fun k : PadicHua.Delta => ⟨PadicHua.ergodicLaw p k, inferInstance⟩) :=
  PadicHua.continuous_ergodicLaw p
example (p : ℕ) [Fact p.Prime] (K : ℕ → PadicHua.Delta) (k : PadicHua.Delta)
    (hK : Tendsto K atTop (𝓝 k)) :
    Tendsto (β := ProbabilityMeasure (PadicHua.InfMat p))
      (fun n => ⟨PadicHua.ergodicLaw p (K n), inferInstance⟩) atTop
      (𝓝 (⟨PadicHua.ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (PadicHua.InfMat p))) :=
  (PadicHua.continuous_ergodicLaw p).tendsto k |>.comp hK
example :
    ContinuousAt (Y := ProbabilityMeasure (PadicHua.InfMat 2))
      (fun k : PadicHua.Delta => ⟨PadicHua.ergodicLaw 2 k, inferInstance⟩)
      (⟨fun _ => ((-3 : ℤ) : PadicHua.Exponent), fun _ _ _ => le_rfl⟩ : PadicHua.Delta) := by
  apply PadicHua.continuousAt_ergodicLaw_of_finite_tail 2 _ (-3)
  simp [PadicHua.tailExponent]
