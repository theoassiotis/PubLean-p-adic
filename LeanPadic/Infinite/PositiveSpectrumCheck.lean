import LeanPadic.Infinite.PositiveSpectrum
#print axioms PadicHua.randomEntry_partitionParameter_finite
#print axioms PadicHua.positiveSpectrum_energy_eq_of_frames
#print axioms PadicHua.ae_eventually_positiveSpectrum_tailCount
#check PadicHua.ae_eventually_positiveSpectrum_tailCount
open MeasureTheory
example (p : ℕ) [Fact p.Prime] (lam : PadicHua.Partition) :
    ∀ᵐ ω ∂PadicHua.noiseLaw p, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ m : ℕ,
      PadicHua.spectrumTailCount (PadicHua.singularNumbers p N
        (PadicHua.corner p N (PadicHua.randomEntry p (PadicHua.partitionParameter lam) ω))) (m : ℤ) =
        PadicHua.columnLength lam m := PadicHua.ae_eventually_positiveSpectrum_tailCount p lam
example (lam : PadicHua.Partition) :
    ∀ᵐ ω ∂PadicHua.noiseLaw 2, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ m : ℕ,
      PadicHua.spectrumTailCount (PadicHua.singularNumbers 2 N
        (PadicHua.corner 2 N (PadicHua.randomEntry 2 (PadicHua.partitionParameter lam) ω))) (m : ℤ) =
        PadicHua.columnLength lam m := PadicHua.ae_eventually_positiveSpectrum_tailCount 2 lam
example (p : ℕ) [Fact p.Prime] (lam : PadicHua.Partition)
    (h : PadicHua.partitionLength lam = 0) (ω : PadicHua.Noise p) :
    PadicHua.randomEntry p (PadicHua.partitionParameter lam) ω =
      fun i j => (ω (2, i, j) : ℚ_[p]) := by
  funext i j
  rw [PadicHua.randomEntry_partitionParameter_finite]
  simp [h]
