import LeanPadic.Infinite.TailSpectrum
#print axioms PadicHua.continuous_randomEntry_of_finite_tail
#print axioms PadicHua.spectrumTailCount_eq_dim_of_scaled_near_identity
#print axioms PadicHua.ae_tailUnitMinorEvent
#print axioms PadicHua.ae_all_eventually_spectrumTailCount_ge_finite_tail
#check PadicHua.ae_all_eventually_spectrumTailCount_ge_finite_tail
open MeasureTheory
example (p : ℕ) [Fact p.Prime] (k : PadicHua.Delta) (c : ℤ)
    (hc : PadicHua.tailExponent k = (c : PadicHua.Exponent)) :
    ∀ᵐ ω ∂PadicHua.noiseLaw p, ∀ L : ℕ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      L ≤ PadicHua.spectrumTailCount (PadicHua.singularNumbers p N
        (PadicHua.corner p N (PadicHua.randomEntry p k ω))) (c - 1) :=
  PadicHua.ae_all_eventually_spectrumTailCount_ge_finite_tail p k c hc
example (k : PadicHua.Delta) (hc : PadicHua.tailExponent k = ((-3 : ℤ) : PadicHua.Exponent)) :
    ∀ᵐ ω ∂PadicHua.noiseLaw 2, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      2 ≤ PadicHua.spectrumTailCount (PadicHua.singularNumbers 2 N
        (PadicHua.corner 2 N (PadicHua.randomEntry 2 k ω))) (-4) := by
  simpa using PadicHua.ae_eventually_spectrumTailCount_ge_finite_tail 2 k (-3) hc 2
