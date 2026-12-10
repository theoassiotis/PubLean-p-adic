import LeanPadic.Infinite.BlockSwap
#print axioms PadicHua.exists_blockSwapNoiseIndex_disjoint
#print axioms PadicHua.randomEntry_blockSwapNoise_action
#print axioms PadicHua.invariant_event_blockSwap
#check PadicHua.invariant_event_blockSwap
example (p : ℕ) [Fact p.Prime] (k : PadicHua.Delta) (ω : PadicHua.Noise p) :
    PadicHua.randomEntry p k (PadicHua.blockSwapNoise p 0 ω) =
      PadicHua.action p (PadicHua.blockSwapIntegralGL p 0) (PadicHua.blockSwapIntegralGL p 0)
        (PadicHua.randomEntry p k ω) := PadicHua.randomEntry_blockSwapNoise_action p 0 k ω
example (p : ℕ) [Fact p.Prime] (k : PadicHua.Delta)
    (A : Set (PadicHua.InfMat p))
    (hA : ∀ (N : ℕ) (B C : PadicHua.IntegralGL p N), (PadicHua.action p B C) ⁻¹' A = A)
    (F : Finset PadicHua.NoiseIndex) :
    ∃ σ : PadicHua.NoiseIndex ≃ PadicHua.NoiseIndex,
      Disjoint (F : Set PadicHua.NoiseIndex) (σ '' (F : Set PadicHua.NoiseIndex)) ∧
      MeasureTheory.MeasurePreserving (fun ω : PadicHua.Noise p => fun i => ω (σ i))
        (PadicHua.noiseLaw p) (PadicHua.noiseLaw p) ∧
      (fun ω : PadicHua.Noise p => fun i => ω (σ i)) ⁻¹' ((PadicHua.randomEntry p k) ⁻¹' A) =
        (PadicHua.randomEntry p k) ⁻¹' A := PadicHua.invariant_event_blockSwap p k A hA F
