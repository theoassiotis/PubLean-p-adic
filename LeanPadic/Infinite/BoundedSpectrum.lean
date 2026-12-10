module

public import LeanPadic.Infinite.Measurability
public import LeanPadic.Singular.Interlacing
public import LeanPadic.Asymptotic.MonotoneLimit

/-! Every realization of the source series has bounded regular corner spectra. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical BigOperators NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

private theorem boundedSpectrum_norm_tsum_le_one (f : ℕ → ℚ_[p])
    (hf : Summable f) (h : ∀ n, ‖f n‖ ≤ 1) : ‖∑' n, f n‖ ≤ 1 := by
  apply (isClosed_le continuous_norm continuous_const).mem_of_tendsto hf.hasSum
  apply Eventually.of_forall
  intro s
  change ‖∑ n ∈ s, f n‖₊ ≤ (1 : ℝ≥0)
  exact IsUltrametricDist.nnnorm_sum_le_of_forall_le (fun n _ => h n)

/-- Scaling by an upper exponent bound makes every actual source entry integral. -/
theorem randomEntry_scaled_norm_le_one (k : Delta) (ω : Noise p) (b : ℤ)
    (hk : ∀ n, k.val n ≤ (b : Exponent)) (i j : ℕ) :
    ‖(p : ℚ_[p]) ^ b * randomEntry p k ω i j‖ ≤ 1 := by
  have hcoeff (e : Exponent) (he : e ≤ (b : Exponent)) :
      ‖(p : ℚ_[p]) ^ b * diagEntry p e‖ ≤ 1 :=
    le_of_not_gt (fun h => (not_lt_of_ge he) ((one_lt_norm_scaled_diagEntry_iff p b e).mp h))
  have htail : tailExponent k ≤ (b : Exponent) :=
    (csInf_le (OrderBot.bddBelow _) (Set.mem_range_self 0)).trans (hk 0)
  let f : ℕ → ℚ_[p] := fun n => if tailExponent k < k.val n then
    diagEntry p (k.val n) * (ω (0, n, i) : ℚ_[p]) * (ω (1, n, j) : ℚ_[p]) else 0
  have hs : Summable (fun n => (p : ℚ_[p]) ^ b * f n) :=
    (ergodicSeries_converges p k ω i j).mul_left _
  have hterm (n : ℕ) : ‖(p : ℚ_[p]) ^ b * f n‖ ≤ 1 := by
    dsimp [f]
    split_ifs
    · rw [← mul_assoc, ← mul_assoc, norm_mul, norm_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (ω (1, n, j)).property).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (ω (0, n, i)).property).trans
            (hcoeff _ (hk n)))
    · simp
  change ‖(p : ℚ_[p]) ^ b * ((∑' n, f n) + _)‖ ≤ 1
  rw [mul_add, ← tsum_mul_left]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le
  · exact boundedSpectrum_norm_tsum_le_one p _ hs hterm
  · rw [← mul_assoc, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ω (2, i, j)).property).trans (hcoeff _ htail)

/-- A common exponent bound also bounds every entry norm by the corresponding prime power. -/
theorem randomEntry_norm_le_prime_zpow (k : Delta) (ω : Noise p) (b : ℤ)
    (hk : ∀ n, k.val n ≤ (b : Exponent)) (i j : ℕ) :
    ‖randomEntry p k ω i j‖ ≤ (p : ℝ) ^ b := by
  have h := randomEntry_scaled_norm_le_one p k ω b hk i j
  rw [norm_mul, Padic.norm_p_zpow, zpow_neg] at h
  have hp : 0 < (p : ℝ) := zero_lt_one.trans (prime_real_one_lt p)
  simpa using (inv_mul_le_iff₀ (zpow_pos hp b)).mp h

theorem randomEntry_eq_zero_of_top_bot (k : Delta) (ω : Noise p) (hk : k.val 0 = ⊥) :
    randomEntry p k ω = 0 := by
  have hall (n : ℕ) : k.val n = ⊥ :=
    le_bot_iff.mp (by simpa [hk] using k.property (Nat.zero_le n))
  have htail : tailExponent k = ⊥ :=
    le_bot_iff.mp (by
      have h := csInf_le (OrderBot.bddBelow (Set.range k.val)) (Set.mem_range_self 0)
      simpa [tailExponent, hk] using h)
  funext i j
  simp [randomEntry, hall, htail]

/-- Entrywise integrality after scaling bounds each actual singular exponent. -/
theorem singularNumbers_le_of_scaled_entry_bound {N : ℕ} (Z : FinMat p N) (b : ℤ)
    (hZ : ∀ i j, ‖(p : ℚ_[p]) ^ b * Z i j‖ ≤ 1) (j : Fin N) :
    (singularNumbers p N Z).val j ≤ (b : Exponent) := by
  have hc := spectrumTailCount_le_rank_of_add p Z 0 Z (by simp) b hZ
  simp only [Matrix.rank_zero] at hc
  by_contra hj
  have hlt := (index_lt_spectrumTailCount_iff (singularNumbers p N Z) b j).mpr (lt_of_not_ge hj)
  omega

/-- Every realization has one integer bound for all corner singular coordinates. -/
theorem randomEntry_cornerExponent_bounded (k : Delta) (ω : Noise p) :
    ∃ b : ℤ, ∀ j N, cornerExponent p (randomEntry p k ω) j N ≤ (b : Exponent) := by
  have hex : ∃ b : ℤ, ∀ n, k.val n ≤ (b : Exponent) := by
    cases h : k.val 0 using WithBot.recBotCoe with
    | bot => exact ⟨0, fun n => (k.property (Nat.zero_le n)).trans (by simp [h])⟩
    | coe b => exact ⟨b, fun n => by simpa [h] using k.property (Nat.zero_le n)⟩
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, fun j N => ?_⟩
  unfold cornerExponent
  split_ifs with hj
  · exact singularNumbers_le_of_scaled_entry_bound p _ b
      (fun i j => randomEntry_scaled_norm_le_one p k ω b hb i.val j.val) ⟨j, hj⟩
  · exact bot_le

/-- Every actual source realization is regular; this does not identify its limiting parameter. -/
theorem randomEntry_cornerSpectrumConverges (k : Delta) (ω : Noise p) :
    CornerSpectrumConverges p (randomEntry p k ω)
      (boundedCornerSpectrum p (randomEntry p k ω)) := by
  apply cornerSpectrumConverges_boundedCornerSpectrum p
  · exact singularNumbers_corner_coordinate_monotone p _
  · exact randomEntry_cornerExponent_bounded p k ω

theorem randomEntry_mem_boundedMonotoneCorners (k : Delta) (ω : Noise p) :
    randomEntry p k ω ∈ boundedMonotoneCorners p :=
  ⟨singularNumbers_corner_coordinate_monotone p _, randomEntry_cornerExponent_bounded p k ω⟩

/-- The actual parameter law is supported on the proven regularity locus. -/
theorem ergodicLaw_ae_boundedMonotoneCorners (k : Delta) :
    ∀ᵐ Z ∂ergodicLaw p k, Z ∈ boundedMonotoneCorners p := by
  change ∀ᵐ Z ∂(noiseLaw p).map (randomEntry p k), Z ∈ boundedMonotoneCorners p
  apply (ae_map_iff (randomEntry_measurable p k).aemeasurable
    (measurableSet_boundedMonotoneCorners p)).mpr
  exact Eventually.of_forall (randomEntry_mem_boundedMonotoneCorners p k)

theorem ergodicLaw_ae_cornerSpectrumConverges (k : Delta) :
    ∀ᵐ Z ∂ergodicLaw p k, CornerSpectrumConverges p Z (boundedCornerSpectrum p Z) :=
  (ergodicLaw_ae_boundedMonotoneCorners p k).mono
    (fun _ h => (boundedCornerSpectrum_spec p h).1)

end PadicHua
