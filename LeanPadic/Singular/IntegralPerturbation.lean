module

public import LeanPadic.Corner.RectGamma

/-! Integral additive perturbations preserve the intrinsic all-minors gamma.
The proof applies to arbitrary rectangular matrices, including singular matrices
and dimension zero; it does not assert asymptotic spectral classification. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Replacing any collection of rows of a minor by arbitrary integral rows
cannot make its determinant norm exceed the original rectangular gamma. -/
theorem mixed_minor_nnnorm_le_rectGamma {m n r : ℕ}
    (Z : Matrix (Fin m) (Fin n) ℚ_[p]) (hr : r ≤ min m n)
    (f : Fin r → Fin m) (g : Fin r → Fin n) (M : Matrix (Fin r) (Fin r) ℚ_[p])
    (hM : ∀ i, (∀ j, M i j = Z (f i) (g j)) ∨ (∀ j, ‖M i j‖ ≤ 1)) :
    ‖M.det‖₊ ≤ rectGamma p Z := by
  induction r with
  | zero => simpa using one_le_rectGamma p Z
  | succ r ih =>
    by_cases hfull : ∀ i j, M i j = Z (f i) (g j)
    · have hmat : M = Z.submatrix f g := by ext i j; exact hfull i j
      rw [hmat]
      exact minor_nnnorm_le_rectGamma p Z ⟨r + 1, by omega⟩ f g
    · obtain ⟨i, hi⟩ : ∃ i, ¬ ∀ j, M i j = Z (f i) (g j) := by
        simpa only [not_forall] using hfull
      have hrow : ∀ j, ‖M i j‖ ≤ 1 := (hM i).resolve_left hi
      rw [Matrix.det_succ_row M i]
      apply IsUltrametricDist.nnnorm_sum_le_of_forall_le
      intro j hj
      simp only [nnnorm_mul, nnnorm_pow, nnnorm_neg, nnnorm_one, one_pow, one_mul]
      have hminor : ‖(M.submatrix i.succAbove j.succAbove).det‖₊ ≤ rectGamma p Z := by
        apply ih (by omega) (f ∘ i.succAbove) (g ∘ j.succAbove)
        intro k
        rcases hM (i.succAbove k) with h | h
        · exact Or.inl (fun l => h (j.succAbove l))
        · exact Or.inr (fun l => h (j.succAbove l))
      exact (mul_le_of_le_one_left (zero_le : (0 : ℝ≥0) ≤
        ‖(M.submatrix i.succAbove j.succAbove).det‖₊)
          (show ‖M i j‖₊ ≤ 1 from hrow j)).trans hminor

/-- A determinant expansion into mixed rows controls every perturbed minor. -/
theorem rectGamma_add_le_of_integral {m n : ℕ}
    (Z W : Matrix (Fin m) (Fin n) ℚ_[p]) (hW : ∀ i j, ‖W i j‖ ≤ 1) :
    rectGamma p (Z + W) ≤ rectGamma p Z := by
  apply (rectGamma_le_iff p _ _).mpr
  intro r f g
  have hdet : ((Z + W).submatrix f g).det =
      ∑ s : Finset (Fin r.val), (Matrix.of (s.piecewise (Z.submatrix f g) (W.submatrix f g))).det := by
    exact (Matrix.detRowAlternating (R := ℚ_[p]) (n := Fin r.val)).map_add_univ
      (Z.submatrix f g) (W.submatrix f g)
  rw [hdet]
  apply IsUltrametricDist.nnnorm_sum_le_of_forall_le
  intro s hs
  apply mixed_minor_nnnorm_le_rectGamma p Z (by have := r.isLt; omega) f g
  intro i
  by_cases hi : i ∈ s
  · exact Or.inl (fun j => by simp [Finset.piecewise, hi])
  · exact Or.inr (fun j => by simpa [Finset.piecewise, hi] using hW (f i) (g j))

/-- An arbitrary integral perturbation leaves rectangular gamma unchanged. -/
theorem rectGamma_add_integral {m n : ℕ}
    (Z W : Matrix (Fin m) (Fin n) ℚ_[p]) (hW : ∀ i j, ‖W i j‖ ≤ 1) :
    rectGamma p (Z + W) = rectGamma p Z := by
  apply le_antisymm (rectGamma_add_le_of_integral p Z W hW)
  have hneg : ∀ i j, ‖(-W) i j‖ ≤ 1 := by simpa using hW
  have h := rectGamma_add_le_of_integral p (Z + W) (-W) hneg
  simpa using h

/-- Integral additive noise leaves the square-matrix gamma unchanged. -/
theorem gamma_add_integral {N : ℕ} (Z W : FinMat p N) (hW : ∀ i j, ‖W i j‖ ≤ 1) :
    gamma p N (Z + W) = gamma p N Z := by
  simpa only [rectGamma_square] using rectGamma_add_integral p Z W hW

/-- Integral perturbation remains harmless after any scalar contraction. -/
theorem rectGamma_smul_add_integral {m n : ℕ}
    (Z W : Matrix (Fin m) (Fin n) ℚ_[p]) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (c : ℚ_[p]) (hc : ‖c‖ ≤ 1) :
    rectGamma p (c • (Z + W)) = rectGamma p (c • Z) := by
  rw [smul_add]
  apply rectGamma_add_integral p
  intro i j
  change ‖c * W i j‖ ≤ 1
  rw [norm_mul]
  exact (mul_le_mul hc (hW i j) (norm_nonneg _) zero_le_one).trans (by simp)

/-- Square-matrix version of scalar-contracted integral perturbation. -/
theorem gamma_smul_add_integral {N : ℕ} (Z W : FinMat p N)
    (hW : ∀ i j, ‖W i j‖ ≤ 1) (c : ℚ_[p]) (hc : ‖c‖ ≤ 1) :
    gamma p N (c • (Z + W)) = gamma p N (c • Z) := by
  simpa only [rectGamma_square] using rectGamma_smul_add_integral p Z W hW c hc

/-- All nonnegative uniformizer scales preserve gamma under integral noise. -/
theorem gamma_prime_pow_smul_add_integral {N : ℕ} (Z W : FinMat p N)
    (hW : ∀ i j, ‖W i j‖ ≤ 1) (k : ℕ) :
    gamma p N ((p : ℚ_[p]) ^ k • (Z + W)) =
      gamma p N ((p : ℚ_[p]) ^ k • Z) := by
  apply gamma_smul_add_integral p Z W hW
  rw [Padic.norm_p_pow]
  exact zpow_le_one_of_nonpos₀ (prime_real_one_lt p).le (by omega)

end PadicHua
