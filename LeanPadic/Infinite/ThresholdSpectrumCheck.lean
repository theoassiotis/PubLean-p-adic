import LeanPadic.Infinite.ThresholdSpectrum
#print axioms PadicHua.randomEntry_threshold_prefix
#print axioms PadicHua.norm_thresholdRemainder_le_one
#print axioms PadicHua.ae_eventually_spectrumTailCount_eq_threshold
#print axioms PadicHua.ae_all_eventually_spectrumTailCount_eq_threshold
#check PadicHua.ae_eventually_spectrumTailCount_eq_threshold
open MeasureTheory
example (p : ℕ) [Fact p.Prime] (k : PadicHua.Delta) (m : ℤ)
    (hm : PadicHua.tailExponent k < (m : PadicHua.Exponent)) :
    ∀ᵐ ω ∂PadicHua.noiseLaw p, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      PadicHua.spectrumTailCount (PadicHua.singularNumbers p N
        (PadicHua.corner p N (PadicHua.randomEntry p k ω))) m =
        ({n : ℕ | (m : PadicHua.Exponent) < k.val n} : Set ℕ).ncard :=
  PadicHua.ae_eventually_spectrumTailCount_eq_threshold p k m hm
example (k : PadicHua.Delta) (hk : PadicHua.tailExponent k = ⊥) :
    ∀ᵐ ω ∂PadicHua.noiseLaw 2, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      PadicHua.spectrumTailCount (PadicHua.singularNumbers 2 N
        (PadicHua.corner 2 N (PadicHua.randomEntry 2 k ω))) (-3) =
        ({n : ℕ | ((-3 : ℤ) : PadicHua.Exponent) < k.val n} : Set ℕ).ncard := by
  apply PadicHua.ae_eventually_spectrumTailCount_eq_threshold 2 k (-3)
  rw [hk]
  exact WithBot.bot_lt_coe _
