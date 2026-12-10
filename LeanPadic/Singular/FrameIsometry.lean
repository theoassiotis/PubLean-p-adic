module

public import LeanPadic.Corner.RectGamma
public import LeanPadic.Singular.IntegralPerturbation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Integral rectangular multipliers contract the all-minors gamma. Integral
one-sided inverses give equality; concrete unit minors supply such inverses. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Minors of every order are bounded by rectangular gamma: if their order is
too large then a row or column repeats and their determinant vanishes. -/
theorem minor_nnnorm_le_rectGamma_any_order {m n k : ℕ}
    (Z : Matrix (Fin m) (Fin n) ℚ_[p]) (f : Fin k → Fin m) (g : Fin k → Fin n) :
    ‖(Z.submatrix f g).det‖₊ ≤ rectGamma p Z := by
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · have hfm : k ≤ m := by simpa using Fintype.card_le_of_injective f hf
      have hgn : k ≤ n := by simpa using Fintype.card_le_of_injective g hg
      exact minor_nnnorm_le_rectGamma p Z ⟨k, by omega⟩ f g
    · obtain ⟨i, j, hij, hgj⟩ : ∃ i j, i ≠ j ∧ g i = g j := by
        simpa only [Function.Injective, not_forall, exists_prop, and_comm] using hg
      have hz : (Z.submatrix f g).det = 0 :=
        Matrix.det_zero_of_column_eq hij (fun k => by simp [hgj])
      rw [hz, nnnorm_zero]
      exact zero_le
  · obtain ⟨i, j, hij, hfj⟩ : ∃ i j, i ≠ j ∧ f i = f j := by
      simpa only [Function.Injective, not_forall, exists_prop, and_comm] using hf
    have hz : (Z.submatrix f g).det = 0 :=
      Matrix.det_zero_of_row_eq hij (by funext k; simp [hfj])
    rw [hz, nnnorm_zero]
    exact zero_le

/-- Rectangular row-multilinearity with an arbitrary inner dimension. -/
theorem det_rectangular_submatrix_mul_left {m r n k : ℕ}
    (A : Matrix (Fin m) (Fin r) ℚ_[p]) (Z : Matrix (Fin r) (Fin n) ℚ_[p])
    (f : Fin k → Fin m) (g : Fin k → Fin n) :
    ((A * Z).submatrix f g).det =
      ∑ h : Fin k → Fin r, (∏ i, A (f i) (h i)) * (Z.submatrix h g).det := by
  have hm := (Matrix.detRowAlternating (R := ℚ_[p]) (n := Fin k)).toMultilinearMap.map_sum
    (fun (i : Fin k) (j : Fin r) => A (f i) j • (fun l : Fin k => Z j (g l)))
  change (Matrix.detRowAlternating (fun i => ∑ j : Fin r,
    A (f i) j • (fun l : Fin k => Z j (g l)))) = _ at hm
  calc
    _ = Matrix.detRowAlternating (fun i => ∑ j : Fin r,
        A (f i) j • (fun l : Fin k => Z j (g l))) := by
      congr 1
      ext i j
      simp [Matrix.mul_apply]
    _ = ∑ h : Fin k → Fin r,
        Matrix.detRowAlternating (fun i => A (f i) (h i) •
          (fun l : Fin k => Z (h i) (g l))) := hm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h hh
      exact Matrix.det_mul_column (fun i => A (f i) (h i)) (Z.submatrix h g)

/-- Any integral rectangular left multiplier contracts gamma. -/
theorem rectGamma_rect_mul_left_le {m r n : ℕ}
    (A : Matrix (Fin m) (Fin r) ℚ_[p]) (Z : Matrix (Fin r) (Fin n) ℚ_[p])
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : rectGamma p (A * Z) ≤ rectGamma p Z := by
  apply (rectGamma_le_iff p _ _).mpr
  intro k f g
  rw [det_rectangular_submatrix_mul_left]
  apply IsUltrametricDist.nnnorm_sum_le_of_forall_le
  intro h hh
  rw [nnnorm_mul]
  have hprod : ‖∏ i : Fin k.val, A (f i) (h i)‖₊ ≤ 1 := by
    rw [nnnorm_prod]
    exact Finset.prod_le_one (fun i _ => hA (f i) (h i))
  exact (mul_le_of_le_one_left (zero_le) hprod).trans
    (minor_nnnorm_le_rectGamma_any_order p Z h g)

/-- Any integral rectangular right multiplier contracts gamma. -/
theorem rectGamma_rect_mul_right_le {m r n : ℕ}
    (Z : Matrix (Fin m) (Fin r) ℚ_[p]) (A : Matrix (Fin r) (Fin n) ℚ_[p])
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : rectGamma p (Z * A) ≤ rectGamma p Z := by
  calc
    _ = rectGamma p (Z * A).transpose := (rectGamma_transpose p _).symm
    _ = rectGamma p (A.transpose * Z.transpose) := by rw [Matrix.transpose_mul]
    _ ≤ rectGamma p Z.transpose := rectGamma_rect_mul_left_le p _ _ (fun i j => hA j i)
    _ = _ := rectGamma_transpose p Z

/-- Integral rectangular frames with integral left/right inverses preserve
exactly the gamma of the intervening matrix. The inverse hypotheses are visible. -/
theorem rectGamma_integral_frames {m r s n : ℕ}
    (A : Matrix (Fin m) (Fin r) ℚ_[p]) (D : Matrix (Fin r) (Fin s) ℚ_[p])
    (C : Matrix (Fin s) (Fin n) ℚ_[p])
    (L : Matrix (Fin r) (Fin m) ℚ_[p]) (R : Matrix (Fin n) (Fin s) ℚ_[p])
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hC : ∀ i j, ‖C i j‖ ≤ 1)
    (hL : ∀ i j, ‖L i j‖ ≤ 1) (hR : ∀ i j, ‖R i j‖ ≤ 1)
    (hLA : L * A = 1) (hCR : C * R = 1) :
    rectGamma p (A * D * C) = rectGamma p D := by
  apply le_antisymm
  · exact (rectGamma_rect_mul_right_le p _ _ hC).trans
      (rectGamma_rect_mul_left_le p _ _ hA)
  · have h := (rectGamma_rect_mul_right_le p (L * (A * D * C)) R hR).trans
      (rectGamma_rect_mul_left_le p L (A * D * C) hL)
    have heq : L * (A * D * C) * R = D := by
      calc
        _ = (L * A) * D * (C * R) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hLA, hCR, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h

/-- The coordinate row projection selecting a displayed minor. -/
def frameRowProjection {m r : ℕ} (f : Fin r → Fin m) : Matrix (Fin r) (Fin m) ℤ_[p] :=
  (1 : Matrix (Fin m) (Fin m) ℤ_[p]).submatrix f id

/-- A concrete unit row minor supplies an integral left inverse. -/
theorem exists_integral_leftInverse_of_unit_minor {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) ℤ_[p]) (f : Fin r → Fin m)
    (hminor : IsUnit (A.submatrix f id).det) :
    ∃ L : Matrix (Fin r) (Fin m) ℤ_[p], L * A = 1 := by
  obtain ⟨B, hB⟩ := (Matrix.isUnit_iff_isUnit_det (A.submatrix f id)).mpr hminor
  refine ⟨B⁻¹.val * frameRowProjection p f, ?_⟩
  rw [Matrix.mul_assoc]
  have hp : frameRowProjection p f * A = A.submatrix f id := by
    exact Matrix.one_submatrix_mul f (Equiv.refl _) A
  rw [hp, ← hB]
  exact B.inv_val

/-- A concrete unit column minor supplies an integral right inverse. -/
theorem exists_integral_rightInverse_of_unit_minor {r n : ℕ}
    (C : Matrix (Fin r) (Fin n) ℤ_[p]) (g : Fin r → Fin n)
    (hminor : IsUnit (C.submatrix id g).det) :
    ∃ R : Matrix (Fin n) (Fin r) ℤ_[p], C * R = 1 := by
  have ht : IsUnit (C.transpose.submatrix g id).det := by
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
    exact hminor
  obtain ⟨L, hL⟩ := exists_integral_leftInverse_of_unit_minor p C.transpose g ht
  refine ⟨L.transpose, ?_⟩
  have h := congrArg Matrix.transpose hL
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using h

/-- Field-valued left inverse with its entrywise integral bound exposed. -/
theorem exists_field_integral_leftInverse_of_unit_minor {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) ℤ_[p]) (f : Fin r → Fin m)
    (hminor : IsUnit (A.submatrix f id)) :
    ∃ L : Matrix (Fin r) (Fin m) ℚ_[p],
      (∀ i j, ‖L i j‖ ≤ 1) ∧ L * A.map PadicInt.Coe.ringHom = 1 := by
  obtain ⟨L, hL⟩ := exists_integral_leftInverse_of_unit_minor p A f
    ((Matrix.isUnit_iff_isUnit_det _).mp hminor)
  refine ⟨L.map PadicInt.Coe.ringHom, fun i j => (L i j).property, ?_⟩
  have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℤ_[p] => M.map PadicInt.Coe.ringHom) hL
  simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using h

/-- Field-valued right inverse with its entrywise integral bound exposed. -/
theorem exists_field_integral_rightInverse_of_unit_minor {r n : ℕ}
    (C : Matrix (Fin r) (Fin n) ℤ_[p]) (g : Fin r → Fin n)
    (hminor : IsUnit (C.submatrix id g)) :
    ∃ R : Matrix (Fin n) (Fin r) ℚ_[p],
      (∀ i j, ‖R i j‖ ≤ 1) ∧ C.map PadicInt.Coe.ringHom * R = 1 := by
  obtain ⟨R, hR⟩ := exists_integral_rightInverse_of_unit_minor p C g
    ((Matrix.isUnit_iff_isUnit_det _).mp hminor)
  refine ⟨R.map PadicInt.Coe.ringHom, fun i j => (R i j).property, ?_⟩
  have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℤ_[p] => M.map PadicInt.Coe.ringHom) hR
  simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using h

/-- Concrete integral unit minors discharge both inverse hypotheses of the
frame isometry. No separate rank premise is required. -/
theorem rectGamma_integral_frames_of_unit_minors {m r s n : ℕ}
    (A : Matrix (Fin m) (Fin r) ℤ_[p]) (D : Matrix (Fin r) (Fin s) ℚ_[p])
    (C : Matrix (Fin s) (Fin n) ℤ_[p]) (f : Fin r → Fin m) (g : Fin s → Fin n)
    (hA : IsUnit (A.submatrix f id)) (hC : IsUnit (C.submatrix id g)) :
    rectGamma p (A.map PadicInt.Coe.ringHom * D * C.map PadicInt.Coe.ringHom) =
      rectGamma p D := by
  obtain ⟨L, hL, hLA⟩ := exists_field_integral_leftInverse_of_unit_minor p A f hA
  obtain ⟨R, hR, hCR⟩ := exists_field_integral_rightInverse_of_unit_minor p C g hC
  exact rectGamma_integral_frames p _ D _ L R (fun i j => (A i j).property)
    (fun i j => (C i j).property) hL hR hLA hCR

/-- The finite-rank diagonal signal has exactly its expected gamma whenever
its two integral spatial frames display unit minors. -/
theorem gamma_integral_frame_diagonal {N r : ℕ}
    (X Y : Matrix (Fin N) (Fin r) ℤ_[p]) (f g : Fin r → Fin N)
    (hX : IsUnit (X.submatrix f id)) (hY : IsUnit (Y.submatrix g id))
    (d : Fin r → ℚ_[p]) :
    gamma p N (X.map PadicInt.Coe.ringHom * Matrix.diagonal d *
      (Y.map PadicInt.Coe.ringHom).transpose) = ∏ j, max 1 ‖d j‖₊ := by
  have hY' : IsUnit (Y.transpose.submatrix id g) := by
    rw [← Matrix.transpose_submatrix, Matrix.isUnit_transpose]
    exact hY
  have h := rectGamma_integral_frames_of_unit_minors p X (Matrix.diagonal d) Y.transpose
    f g hX hY'
  rw [Matrix.transpose_map, rectGamma_square, rectGamma_square, gamma_diagonal] at h
  exact h

/-- Scalar scaling acts only on the displayed diagonal signal coefficients. -/
theorem gamma_integral_frame_diagonal_smul {N r : ℕ}
    (X Y : Matrix (Fin N) (Fin r) ℤ_[p]) (f g : Fin r → Fin N)
    (hX : IsUnit (X.submatrix f id)) (hY : IsUnit (Y.submatrix g id))
    (d : Fin r → ℚ_[p]) (c : ℚ_[p]) :
    gamma p N (c • (X.map PadicInt.Coe.ringHom * Matrix.diagonal d *
      (Y.map PadicInt.Coe.ringHom).transpose)) = ∏ j, max 1 ‖c * d j‖₊ := by
  have hdiag : c • Matrix.diagonal d = Matrix.diagonal (fun j => c * d j) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
  exact gamma_integral_frame_diagonal p X Y f g hX hY _

/-- Integral noise does not change the frame signal's gamma. -/
theorem gamma_integral_frame_diagonal_add_integral {N r : ℕ}
    (X Y : Matrix (Fin N) (Fin r) ℤ_[p]) (f g : Fin r → Fin N)
    (hX : IsUnit (X.submatrix f id)) (hY : IsUnit (Y.submatrix g id))
    (d : Fin r → ℚ_[p]) (W : FinMat p N) (hW : ∀ i j, ‖W i j‖ ≤ 1) :
    gamma p N (X.map PadicInt.Coe.ringHom * Matrix.diagonal d *
      (Y.map PadicInt.Coe.ringHom).transpose + W) = ∏ j, max 1 ‖d j‖₊ := by
  rw [gamma_add_integral p _ W hW]
  exact gamma_integral_frame_diagonal p X Y f g hX hY d

/-- At every contracting scale, a framed finite-rank signal plus integral noise
has exactly the scaled diagonal gamma. -/
theorem gamma_integral_frame_diagonal_smul_add_integral {N r : ℕ}
    (X Y : Matrix (Fin N) (Fin r) ℤ_[p]) (f g : Fin r → Fin N)
    (hX : IsUnit (X.submatrix f id)) (hY : IsUnit (Y.submatrix g id))
    (d : Fin r → ℚ_[p]) (W : FinMat p N) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (c : ℚ_[p]) (hc : ‖c‖ ≤ 1) :
    gamma p N (c • (X.map PadicInt.Coe.ringHom * Matrix.diagonal d *
      (Y.map PadicInt.Coe.ringHom).transpose + W)) = ∏ j, max 1 ‖c * d j‖₊ := by
  rw [gamma_smul_add_integral p _ W hW c hc]
  exact gamma_integral_frame_diagonal_smul p X Y f g hX hY d c

end PadicHua
