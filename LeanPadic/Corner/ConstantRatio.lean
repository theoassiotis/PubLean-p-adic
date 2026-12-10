module

public import LeanPadic.QSeries

/-! The scalar normalization identity in the two-fiber calculation of Proposition 1.5. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The scalar value of the radial integral in dimension `m`. -/
def cornerRadialConstant (m : ℕ) (t : ℝ) : ℝ :=
  (1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ ((m : ℝ) - t))

theorem cornerRadialConstant_pos {m : ℕ} {t : ℝ} (ht : (m : ℝ) < t) :
    0 < cornerRadialConstant p m t := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact div_pos
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (prime_real_one_lt p) (by linarith)))
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (prime_real_one_lt p) (by linarith)))

private theorem prime_rpow_shift (s : ℝ) (k : ℕ) :
    (p : ℝ) ^ (-1 - s - k) = a p s * q p ^ k := by
  have hp : 0 < (p : ℝ) := (zero_lt_one.trans (prime_real_one_lt p))
  rw [a, q, ← Real.rpow_neg_one, ← Real.rpow_natCast,
    ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  congr 1
  ring

private theorem corner_radial_first (s : ℝ) (N : ℕ) :
    cornerRadialConstant p (N + 1) (s + 2 * N + 2) =
      (1 - a p s * q p ^ (2 * N + 1)) / (1 - a p s * q p ^ N) := by
  unfold cornerRadialConstant
  have h₁ : -(s + 2 * (N : ℝ) + 2) = -1 - s - (2 * N + 1 : ℕ) := by push_cast; ring
  have h₂ : ((N + 1 : ℕ) : ℝ) - (s + 2 * N + 2) = -1 - s - N := by push_cast; ring
  rw [h₁, h₂, prime_rpow_shift, prime_rpow_shift]

private theorem corner_radial_second (s : ℝ) (N : ℕ) :
    cornerRadialConstant p N (s + 2 * N + 1) =
      (1 - a p s * q p ^ (2 * N)) / (1 - a p s * q p ^ N) := by
  unfold cornerRadialConstant
  have h₁ : -(s + 2 * (N : ℝ) + 1) = -1 - s - (2 * N : ℕ) := by push_cast; ring
  have h₂ : (N : ℝ) - (s + 2 * N + 1) = -1 - s - N := by ring
  rw [h₁, h₂, prime_rpow_shift, prime_rpow_shift]

/-- The two radial fibers exactly cancel the change in the Hua normalization. -/
theorem huaConstant_corner_ratio {s : ℝ} (hs : -1 < s) (N : ℕ) :
    huaConstant p s (N + 1) * cornerRadialConstant p (N + 1) (s + 2 * N + 2) *
      cornerRadialConstant p N (s + 2 * N + 1) = huaConstant p s N := by
  have hf (k : ℕ) : 1 - a p s * q p ^ k ≠ 0 :=
    ne_of_gt (qPochhammer_factor_pos (a_pos p s).le (a_lt_one p hs)
      (q_pos p).le (q_lt_one p) k)
  have hP : qPochhammer (a p s) (q p) (2 * N) ≠ 0 :=
    ne_of_gt (a_pochhammer_pos p hs (2 * N))
  rw [corner_radial_first, corner_radial_second]
  unfold huaConstant
  rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega]
  rw [qPochhammer_succ, qPochhammer_succ, qPochhammer_succ]
  field_simp [hf N, hf (2 * N), hf (2 * N + 1), hP]

theorem huaConstant_corner_ratio_ofReal {s : ℝ} (hs : -1 < s) (N : ℕ) :
    ENNReal.ofReal (huaConstant p s (N + 1)) *
      ENNReal.ofReal (cornerRadialConstant p (N + 1) (s + 2 * N + 2)) *
      ENNReal.ofReal (cornerRadialConstant p N (s + 2 * N + 1)) =
    ENNReal.ofReal (huaConstant p s N) := by
  have hC := (huaConstant_pos p hs (N + 1)).le
  have hJ : 0 ≤ cornerRadialConstant p (N + 1) (s + 2 * N + 2) := by
    apply (cornerRadialConstant_pos p _).le
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    push_cast
    linarith
  rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC hJ),
    huaConstant_corner_ratio p hs N]

end PadicHua
