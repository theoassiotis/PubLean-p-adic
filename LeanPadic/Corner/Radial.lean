module

public import LeanPadic.Haar.ScalarScaling
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Radial integration in a finite product of p-adic fields. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Volume of a closed scalar ball whose radius is a nonzero scalar norm. -/
theorem scalarHaar_norm_le_norm (a : ℚ_[p]) (ha : a ≠ 0) :
    scalarHaar p {x | ‖x‖ ≤ ‖a‖} = (‖a‖₊ : ℝ≥0∞) := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have h := congrArg (fun μ : Measure ℚ_[p] => μ {x | ‖x‖ ≤ 1})
    (scalarHaar_map_mul p a⁻¹ (inv_ne_zero ha))
  rw [Measure.map_apply (by fun_prop) (by measurability), Measure.smul_apply,
    nnnorm_inv, inv_inv, ENNReal.smul_def, smul_eq_mul, scalarHaar_norm_le_one,
    mul_one] at h
  have hpre : (fun x : ℚ_[p] => a⁻¹ * x) ⁻¹' {x | ‖x‖ ≤ 1} =
      {x | ‖x‖ ≤ ‖a‖} := by
    ext x
    change ‖a⁻¹ * x‖ ≤ 1 ↔ ‖x‖ ≤ ‖a‖
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr ha), mul_one]
  rwa [hpre] at h

/-- Volume of any integral prime-power scalar ball. -/
theorem scalarHaar_norm_le_prime_zpow (k : ℤ) :
    scalarHaar p {x | ‖x‖ ≤ (p : ℝ) ^ k} = ENNReal.ofReal ((p : ℝ) ^ k) := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← norm_diagEntry_coe p k, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
  exact scalarHaar_norm_le_norm p (diagEntry p (k : Exponent)) (zpow_ne_zero _ hp)

/-- Volume of a finite product ball, including the zero-dimensional product. -/
theorem pi_scalarHaar_norm_le_prime_pow (m k : ℕ) :
    (Measure.pi (fun _ : Fin m => scalarHaar p)) {x | ‖x‖ ≤ (p : ℝ) ^ k} =
      ENNReal.ofReal ((p : ℝ) ^ (m * k)) := by
  have hs : {x : Fin m → ℚ_[p] | ‖x‖ ≤ (p : ℝ) ^ k} =
      Set.univ.pi (fun _ : Fin m => {x : ℚ_[p] | ‖x‖ ≤ (p : ℝ) ^ k}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    exact pi_norm_le_iff_of_nonneg (by positivity)
  rw [hs, Measure.pi_pi]
  simp_rw [← zpow_natCast (p : ℝ) k, scalarHaar_norm_le_prime_zpow]
  simp only [zpow_natCast, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, Nat.mul_comm k m]

/-- The truncated norm has a nonnegative integral prime-power radius. -/
theorem exists_max_one_norm_eq_prime_pow (m : ℕ) (x : Fin m → ℚ_[p]) :
    ∃ k : ℕ, max 1 ‖x‖ = (p : ℝ) ^ k := by
  by_cases hx : ‖x‖ ≤ 1
  · exact ⟨0, by simp [max_eq_left hx]⟩
  · have hm : 0 < m := by
      by_contra h
      have hm : m = 0 := by omega
      subst m
      simp [Pi.norm_def] at hx
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨i, hi, hnorm⟩ := Finset.exists_mem_eq_sup Finset.univ
      Finset.univ_nonempty (fun i : Fin m => ‖x i‖₊)
    have hiNorm : ‖x‖ = ‖x i‖ := by
      simpa only [Pi.norm_def, coe_nnnorm] using congrArg (fun z : ℝ≥0 => (z : ℝ)) hnorm
    have hxi : x i ≠ 0 := by
      intro h
      simp [hiNorm, h] at hx
    have hk : 0 ≤ -(x i).valuation := by
      have := lt_of_not_ge hx
      rw [hiNorm, Padic.norm_eq_zpow_neg_valuation hxi] at this
      have := (one_lt_zpow_iff_right₀ (prime_real_one_lt p)).mp this
      omega
    refine ⟨(-(x i).valuation).toNat, ?_⟩
    rw [max_eq_right (le_of_not_ge hx), hiNorm, Padic.norm_eq_zpow_neg_valuation hxi,
      ← zpow_natCast, Int.toNat_of_nonneg hk]

/-- The geometric mass above an integral radius. -/
theorem radial_geometric_tail (r : ℝ≥0∞) (hr : r < 1) (k : ℕ) :
    (∑' n : ℕ, if k ≤ n then (1 - r) * r ^ n else 0) = r ^ k := by
  let f : ℕ → ℝ≥0∞ := fun n => if k ≤ n then (1 - r) * r ^ n else 0
  have hshift := (ENNReal.summable (f := fun n => f (n + k))).sum_add_tsum_nat_add'
  have hz : ∑ n ∈ Finset.range k, f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    dsimp [f]
    exact ite_eq_right (Nat.not_le_of_gt (Finset.mem_range.mp hn))
  rw [hz, zero_add] at hshift
  rw [← hshift]
  dsimp [f]
  simp_rw [ite_eq_left (Nat.le_add_left k _), pow_add]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ← mul_assoc, ENNReal.mul_inv_cancel (tsub_pos_iff_lt.mpr hr).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), one_mul]

/-- A radial weight is the sum of its nested-ball geometric layers. -/
theorem radial_weight_eq_tsum (m : ℕ) (t : ℝ) (ht : 0 < t) (x : Fin m → ℚ_[p]) :
    ENNReal.ofReal ((max 1 ‖x‖ : ℝ) ^ (-t)) =
      ∑' n : ℕ, {y : Fin m → ℚ_[p] | ‖y‖ ≤ (p : ℝ) ^ n}.indicator
        (fun _ => ENNReal.ofReal (1 - (p : ℝ) ^ (-t)) *
          ENNReal.ofReal ((p : ℝ) ^ (-t)) ^ n) x := by
  obtain ⟨k, hk⟩ := exists_max_one_norm_eq_prime_pow p m x
  have hp : 0 < (p : ℝ) := lt_trans zero_lt_one (prime_real_one_lt p)
  have hr : ENNReal.ofReal ((p : ℝ) ^ (-t)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (prime_real_one_lt p) (neg_neg_of_pos ht)
  have hcut (n : ℕ) : ‖x‖ ≤ (p : ℝ) ^ n ↔ k ≤ n := by
    rw [← pow_le_pow_iff_right₀ (prime_real_one_lt p), ← hk]
    exact (max_le_iff.trans (and_iff_right (one_le_pow₀ (prime_real_one_lt p).le))).symm
  rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  rw [show (k : ℝ) * (-t) = (-t) * (k : ℝ) by ring,
    Real.rpow_mul hp.le, Real.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
  symm
  convert radial_geometric_tail (ENNReal.ofReal ((p : ℝ) ^ (-t))) hr k using 1
  apply tsum_congr
  intro n
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, hcut]
  rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]

/-- Exact radial integral for the normalized product additive Haar measure. -/
theorem radial_lintegral_eq (m : ℕ) (t : ℝ) (ht : (m : ℝ) < t) :
    (∫⁻ x : Fin m → ℚ_[p], ENNReal.ofReal ((max 1 ‖x‖ : ℝ) ^ (-t))
      ∂Measure.pi (fun _ : Fin m => scalarHaar p)) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ ((m : ℝ) - t))) := by
  have hp : 0 < (p : ℝ) := lt_trans zero_lt_one (prime_real_one_lt p)
  have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg m) ht
  have hr : (p : ℝ) ^ ((m : ℝ) - t) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (prime_real_one_lt p) (sub_neg.mpr ht)
  have hc : 0 ≤ 1 - (p : ℝ) ^ (-t) :=
    sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (prime_real_one_lt p)
      (neg_neg_of_pos ht0)).le
  calc
    _ = ∫⁻ x : Fin m → ℚ_[p], ∑' n : ℕ,
        {y : Fin m → ℚ_[p] | ‖y‖ ≤ (p : ℝ) ^ n}.indicator
          (fun _ => ENNReal.ofReal (1 - (p : ℝ) ^ (-t)) *
            ENNReal.ofReal ((p : ℝ) ^ (-t)) ^ n) x
        ∂Measure.pi (fun _ : Fin m => scalarHaar p) :=
      lintegral_congr (radial_weight_eq_tsum p m t ht0)
    _ = ∑' n : ℕ, (ENNReal.ofReal (1 - (p : ℝ) ^ (-t)) *
        ENNReal.ofReal ((p : ℝ) ^ (-t)) ^ n) *
        ENNReal.ofReal ((p : ℝ) ^ (m * n)) := by
      rw [lintegral_tsum (fun n => (measurable_const.indicator (by measurability)).aemeasurable)]
      apply tsum_congr
      intro n
      rw [lintegral_indicator_const (by measurability), pi_scalarHaar_norm_le_prime_pow]
    _ = ∑' n : ℕ, ENNReal.ofReal (1 - (p : ℝ) ^ (-t)) *
        ENNReal.ofReal ((p : ℝ) ^ ((m : ℝ) - t)) ^ n := by
      apply tsum_congr
      intro n
      rw [mul_assoc, ← ENNReal.ofReal_pow (Real.rpow_nonneg hp.le _),
        ← ENNReal.ofReal_mul (by positivity), pow_mul, ← mul_pow]
      have hbase : (p : ℝ) ^ (-t) * (p : ℝ) ^ m =
          (p : ℝ) ^ ((m : ℝ) - t) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hp]
        congr 1
        ring
      rw [hbase, ENNReal.ofReal_pow (by positivity)]
    _ = ENNReal.ofReal (1 - (p : ℝ) ^ (-t)) *
        (1 - ENNReal.ofReal ((p : ℝ) ^ ((m : ℝ) - t)))⁻¹ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = _ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.rpow_nonneg hp.le _),
        ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr), ← ENNReal.ofReal_mul hc]
      rfl

end PadicHua
