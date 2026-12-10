import LeanPadic.Infinite.ClassificationTopology
#print axioms PadicHua.tendsto_parameter_of_tendsto_ergodicLaw
#print axioms PadicHua.isEmbedding_ergodicLaw
#print axioms PadicHua.isClosed_range_ergodicLaw
#print axioms PadicHua.isClosedEmbedding_ergodicLaw
#check PadicHua.isEmbedding_ergodicLaw
open MeasureTheory Filter Topology
example (p : ℕ) [Fact p.Prime] :
    Topology.IsEmbedding (Y := ProbabilityMeasure (PadicHua.InfMat p))
      (fun k : PadicHua.Delta => (⟨PadicHua.ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (PadicHua.InfMat p))) :=
  PadicHua.isEmbedding_ergodicLaw p
example :
    Topology.IsClosedEmbedding (Y := ProbabilityMeasure (PadicHua.InfMat 2))
      (fun k : PadicHua.Delta => (⟨PadicHua.ergodicLaw 2 k, inferInstance⟩ : ProbabilityMeasure (PadicHua.InfMat 2))) :=
  PadicHua.isClosedEmbedding_ergodicLaw 2
example (p : ℕ) [Fact p.Prime] (K : ℕ → PadicHua.Delta) (k : PadicHua.Delta)
    (hlaw : Tendsto (β := ProbabilityMeasure (PadicHua.InfMat p))
      (fun n => (⟨PadicHua.ergodicLaw p (K n), inferInstance⟩ : ProbabilityMeasure (PadicHua.InfMat p)))
      atTop (𝓝 (⟨PadicHua.ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (PadicHua.InfMat p)))) :
    Tendsto K atTop (𝓝 k) := PadicHua.tendsto_parameter_of_tendsto_ergodicLaw p K k hlaw
