module

public import LeanPadic.Singular.RankPerturbation

/-! Singular-number threshold counts contract under arbitrary coordinate
compression. In particular, singular numbers interlace square corners. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The singular decomposition splits a matrix into the directions above an
integer threshold and a complementary matrix integral at that scale. -/
theorem exists_singular_threshold_split {N : ℕ} (Z : FinMat p N) (k : DeltaN N)
    (hk : singularWitness p Z k) (m : ℤ) :
    ∃ R W : FinMat p N, Z = R + W ∧ R.rank ≤ spectrumTailCount k m ∧
      (∀ i j, ‖(p : ℚ_[p]) ^ m * W i j‖ ≤ 1) := by
  obtain ⟨B, C, hBC⟩ := hk
  let d : Fin N → ℚ_[p] := fun i => diagEntry p (k.val i)
  let hi : Fin N → ℚ_[p] := fun i => if (m : Exponent) < k.val i then d i else 0
  let lo : Fin N → ℚ_[p] := fun i => if (m : Exponent) < k.val i then 0 else d i
  let R : FinMat p N := finiteAction p B C⁻¹ (Matrix.diagonal hi)
  let W : FinMat p N := finiteAction p B C⁻¹ (Matrix.diagonal lo)
  have hsum : Matrix.diagonal d = Matrix.diagonal hi + Matrix.diagonal lo := by
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    by_cases h : (m : Exponent) < k.val i <;> simp [hi, lo, h]
  have hZ : Z = R + W := by
    rw [hBC]
    change rationalMatrix p B * Matrix.diagonal d * rationalMatrix p C = _
    rw [hsum]
    simp only [R, W, finiteAction, inv_inv, Matrix.mul_add, Matrix.add_mul]
  have hhi (i : Fin N) : hi i ≠ 0 ↔ (m : Exponent) < k.val i := by
    by_cases h : (m : Exponent) < k.val i
    · simp only [hi, h, ite_true, iff_true]
      intro hz
      have hnorm := (one_lt_norm_scaled_diagEntry_iff p m (k.val i)).mpr h
      change 1 < ‖(p : ℚ_[p]) ^ m * d i‖ at hnorm
      rw [hz, mul_zero, norm_zero] at hnorm
      exact (not_lt_of_ge (by norm_num : (0 : ℝ) ≤ 1)) hnorm
    · simp [hi, h]
  have hrank : R.rank ≤ spectrumTailCount k m := by
    calc
      R.rank ≤ (Matrix.diagonal hi).rank :=
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      _ = spectrumTailCount k m := by
        rw [Matrix.rank_diagonal, Fintype.card_subtype]
        simp only [hhi]
        rfl
  have hlow : ∀ i j, ‖((p : ℚ_[p]) ^ m • Matrix.diagonal lo) i j‖ ≤ 1 := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      by_cases h : (m : Exponent) < k.val i
      · simp [lo, h]
      · have hn := (one_lt_norm_scaled_diagEntry_iff p m (k.val i)).not.mpr h
        simpa only [lo, h, ite_false] using le_of_not_gt hn
    · simp [Matrix.smul_apply, hij]
  have hW := finiteAction_norm_le_one p B C⁻¹
    ((p : ℚ_[p]) ^ m • Matrix.diagonal lo) hlow
  refine ⟨R, W, hZ, hrank, ?_⟩
  intro i j
  have hscale : (p : ℚ_[p]) ^ m • W = finiteAction p B C⁻¹
      ((p : ℚ_[p]) ^ m • Matrix.diagonal lo) := by
    simp only [W, finiteAction, Matrix.mul_smul, Matrix.smul_mul]
  have h := hW i j
  rw [← hscale] at h
  exact h

/-- Every integer-threshold singular count contracts under coordinate
compression; no injectivity of the displayed row/column maps is assumed. -/
theorem spectrumTailCount_submatrix_le {N M : ℕ} (Z : FinMat p M)
    (f g : Fin N → Fin M) (m : ℤ) :
    spectrumTailCount (singularNumbers p N (Z.submatrix f g)) m ≤
      spectrumTailCount (singularNumbers p M Z) m := by
  obtain ⟨R, W, hZ, hR, hW⟩ := exists_singular_threshold_split p Z _
    (singularNumbers_spec p M Z) m
  have hcomp : Z.submatrix f g = R.submatrix f g + W.submatrix f g := by rw [hZ]; rfl
  have h := spectrumTailCount_le_rank_of_add p (Z.submatrix f g) (R.submatrix f g)
    (W.submatrix f g) hcomp m (fun i j => hW (f i) (g j))
  exact h.trans ((Matrix.rank_submatrix_le R f g).trans hR)

private theorem exponent_le_of_integer_cuts (x y : Exponent)
    (h : ∀ m : ℤ, (m : Exponent) < x → (m : Exponent) < y) : x ≤ y := by
  cases x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x =>
    cases y using WithBot.recBotCoe with
    | bot =>
      have hx : ((x - 1 : ℤ) : Exponent) < (x : Exponent) := by
        apply WithBot.coe_lt_coe.mpr
        omega
      exact False.elim (not_lt_bot (h (x - 1) hx))
    | coe y =>
      apply WithBot.coe_le_coe.mpr
      by_contra hxy
      have hx : (y : Exponent) < (x : Exponent) := WithBot.coe_lt_coe.mpr (by omega)
      have hy := h y hx
      exact lt_irrefl _ hy

/-- Every common indexed singular exponent of a coordinate compression is at
most the corresponding exponent of the original square matrix. -/
theorem singularNumbers_submatrix_le {N M : ℕ} (Z : FinMat p M)
    (f g : Fin N → Fin M) (j : Fin N) (hj : j.val < M) :
    (singularNumbers p N (Z.submatrix f g)).val j ≤
      (singularNumbers p M Z).val ⟨j.val, hj⟩ := by
  apply exponent_le_of_integer_cuts
  intro m hm
  apply (index_lt_spectrumTailCount_iff _ m ⟨j.val, hj⟩).mp
  exact ((index_lt_spectrumTailCount_iff _ m j).mpr hm).trans_le
    (spectrumTailCount_submatrix_le p Z f g m)

/-- Adjacent square corners have monotone singular exponents. -/
theorem singularNumbers_nextCorner_le {N : ℕ} (Z : FinMat p (N + 1)) (j : Fin N) :
    (singularNumbers p N (nextCorner p N Z)).val j ≤
      (singularNumbers p (N + 1) Z).val j.castSucc := by
  exact singularNumbers_submatrix_le p Z Fin.castSucc Fin.castSucc j (by omega)

/-- Singular exponents increase when a square corner of an infinite matrix is enlarged. -/
theorem singularNumbers_corner_mono (Z : InfMat p) {N M : ℕ} (hNM : N ≤ M) (j : Fin N) :
    (singularNumbers p N (corner p N Z)).val j ≤
      (singularNumbers p M (corner p M Z)).val (j.castLE hNM) := by
  exact singularNumbers_submatrix_le p (corner p M Z) (Fin.castLE hNM) (Fin.castLE hNM)
    j (lt_of_lt_of_le j.isLt hNM)

/-- All integer-threshold counts increase when an infinite square corner is enlarged. -/
theorem spectrumTailCount_corner_mono (Z : InfMat p) {N M : ℕ} (hNM : N ≤ M) (m : ℤ) :
    spectrumTailCount (singularNumbers p N (corner p N Z)) m ≤
      spectrumTailCount (singularNumbers p M (corner p M Z)) m := by
  exact spectrumTailCount_submatrix_le p (corner p M Z) (Fin.castLE hNM) (Fin.castLE hNM) m

/-- Every bottom-padded corner exponent is a monotone sequence in corner size. -/
theorem singularNumbers_corner_coordinate_monotone (Z : InfMat p) (j : ℕ) :
    Monotone (fun N : ℕ => if h : j < N then
      (singularNumbers p N (corner p N Z)).val ⟨j, h⟩ else ⊥) := by
  intro N M hNM
  by_cases hjN : j < N
  · have hjM : j < M := lt_of_lt_of_le hjN hNM
    simp only [dite_eq_left hjN, dite_eq_left hjM]
    exact singularNumbers_corner_mono p Z hNM ⟨j, hjN⟩
  · simp only [dite_eq_right hjN]
    exact bot_le

end PadicHua
