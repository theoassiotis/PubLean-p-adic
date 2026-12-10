import LeanPadic.Infinite.ThresholdBoundary
#print axioms PadicHua.ae_eventually_spectrumTailCount_eq_threshold_of_tail_le
#print axioms PadicHua.ae_all_eventually_spectrumTailCount_eq_threshold_of_tail_le
#check PadicHua.ae_all_eventually_spectrumTailCount_eq_threshold_of_tail_le
#check PadicHua.finite_spectrum_threshold_of_tail_le
open MeasureTheory
example (p : ℕ) [Fact p.Prime] (k : PadicHua.Delta) (m : ℤ)
    (hm : PadicHua.tailExponent k ≤ (m : PadicHua.Exponent)) :
    ∀ᵐ ω ∂PadicHua.noiseLaw p, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      PadicHua.spectrumTailCount (PadicHua.singularNumbers p N
        (PadicHua.corner p N (PadicHua.randomEntry p k ω))) m =
        ({n : ℕ | (m : PadicHua.Exponent) < k.val n} : Set ℕ).ncard :=
  PadicHua.ae_eventually_spectrumTailCount_eq_threshold_of_tail_le p k m hm
example (k : PadicHua.Delta) (hc : PadicHua.tailExponent k = ((-3 : ℤ) : PadicHua.Exponent)) :
    ∀ᵐ ω ∂PadicHua.noiseLaw 2, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      PadicHua.spectrumTailCount (PadicHua.singularNumbers 2 N
        (PadicHua.corner 2 N (PadicHua.randomEntry 2 k ω))) (-3) =
        ({n : ℕ | ((-3 : ℤ) : PadicHua.Exponent) < k.val n} : Set ℕ).ncard :=
  PadicHua.ae_eventually_spectrumTailCount_eq_threshold_of_tail_le 2 k (-3) hc.le
