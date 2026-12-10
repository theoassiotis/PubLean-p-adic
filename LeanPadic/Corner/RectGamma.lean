module

public import LeanPadic.Haar.GammaDiagonal
public import LeanPadic.Corner.Block

/-! All-minors gamma for rectangular matrices, used to integrate a row and a
column separately. On square matrices this is exactly the gamma. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Intrinsic gamma for an `m × n` p-adic matrix. -/
def rectGamma {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℚ_[p]) : ℝ≥0 :=
  Finset.univ.sup fun r : Fin (min m n + 1) =>
    Finset.univ.sup fun f : Fin r.val → Fin m =>
      Finset.univ.sup fun g : Fin r.val → Fin n => ‖(Z.submatrix f g).det‖₊


theorem minor_nnnorm_le_rectGamma {m n : ℕ}
    (Z : Matrix (Fin m) (Fin n) ℚ_[p]) (r : Fin (min m n + 1))
    (f : Fin r.val → Fin m) (g : Fin r.val → Fin n) :
    ‖(Z.submatrix f g).det‖₊ ≤ rectGamma p Z := by
  unfold rectGamma
  apply Finset.le_sup_of_le (Finset.mem_univ r)
  apply Finset.le_sup_of_le (Finset.mem_univ f)
  exact Finset.le_sup (f := fun g : Fin r.val → Fin n => ‖(Z.submatrix f g).det‖₊)
    (Finset.mem_univ g)

theorem rectGamma_le_iff {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℚ_[p]) (a : ℝ≥0) :
    rectGamma p Z ≤ a ↔ ∀ (r : Fin (min m n + 1))
      (f : Fin r.val → Fin m) (g : Fin r.val → Fin n), ‖(Z.submatrix f g).det‖₊ ≤ a := by
  simp only [rectGamma, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

@[simp] theorem rectGamma_square {N : ℕ} (Z : FinMat p N) :
    rectGamma p Z = gamma p N Z := by
  apply le_antisymm
  · apply (rectGamma_le_iff p _ _).mpr
    intro r f g
    exact minor_nnnorm_le_gamma p Z ⟨r.val, by have := r.isLt; omega⟩ f g
  · apply (gamma_le_iff p _ _).mpr
    intro r f g
    exact minor_nnnorm_le_rectGamma p Z ⟨r.val, by simpa only [min_self] using r.isLt⟩ f g

theorem one_le_rectGamma {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℚ_[p]) :
    1 ≤ rectGamma p Z := by
  simpa using minor_nnnorm_le_rectGamma p Z ⟨0, Nat.zero_lt_succ _⟩
    (Fin.elim0 : Fin 0 → Fin m) (Fin.elim0 : Fin 0 → Fin n)

@[simp] theorem rectGamma_transpose {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℚ_[p]) :
    rectGamma p Z.transpose = rectGamma p Z := by
  have h {a b : ℕ} (W : Matrix (Fin a) (Fin b) ℚ_[p]) :
      rectGamma p W.transpose ≤ rectGamma p W := by
    apply (rectGamma_le_iff p _ _).mpr
    intro r f g
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
    exact minor_nnnorm_le_rectGamma p W ⟨r.val, by simpa [min_comm] using r.isLt⟩ g f
  exact le_antisymm (h Z) (by simpa using h Z.transpose)

/-- Rectangular row-multilinearity, without rank assumptions. -/
theorem det_rect_submatrix_mul_left {m n r : ℕ} (A : FinMat p m)
    (Z : Matrix (Fin m) (Fin n) ℚ_[p]) (f : Fin r → Fin m) (g : Fin r → Fin n) :
    ((A * Z).submatrix f g).det =
      ∑ h : Fin r → Fin m, (∏ i, A (f i) (h i)) * (Z.submatrix h g).det := by
  have hm := (Matrix.detRowAlternating (R := ℚ_[p]) (n := Fin r)).toMultilinearMap.map_sum
    (fun (i : Fin r) (j : Fin m) => A (f i) j • (fun k : Fin r => Z j (g k)))
  change (Matrix.detRowAlternating (fun i => ∑ j : Fin m,
    A (f i) j • (fun k : Fin r => Z j (g k)))) = _ at hm
  calc
    _ = Matrix.detRowAlternating (fun i => ∑ j : Fin m,
        A (f i) j • (fun k : Fin r => Z j (g k))) := by
      congr 1
      ext i j
      simp [Matrix.mul_apply]
    _ = ∑ h : Fin r → Fin m,
        Matrix.detRowAlternating (fun i => A (f i) (h i) •
          (fun k : Fin r => Z (h i) (g k))) := hm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h hh
      exact Matrix.det_mul_column (fun i => A (f i) (h i)) (Z.submatrix h g)

theorem rectGamma_mul_left_le_of_integral {m n : ℕ} (A : FinMat p m)
    (Z : Matrix (Fin m) (Fin n) ℚ_[p]) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    rectGamma p (A * Z) ≤ rectGamma p Z := by
  apply (rectGamma_le_iff p _ _).mpr
  intro r f g
  rw [det_rect_submatrix_mul_left]
  apply IsUltrametricDist.nnnorm_sum_le_of_forall_le
  intro h hh
  rw [nnnorm_mul]
  have hprod : ‖∏ i : Fin r.val, A (f i) (h i)‖₊ ≤ 1 := by
    rw [nnnorm_prod]
    exact Finset.prod_le_one (fun i _ => hA (f i) (h i))
  exact (mul_le_of_le_one_left (zero_le) hprod).trans
    (minor_nnnorm_le_rectGamma p Z r h g)

theorem rectGamma_mul_right_le_of_integral {m n : ℕ}
    (Z : Matrix (Fin m) (Fin n) ℚ_[p]) (A : FinMat p n) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    rectGamma p (Z * A) ≤ rectGamma p Z := by
  calc
    _ = rectGamma p (Z * A).transpose := (rectGamma_transpose p _).symm
    _ = rectGamma p (A.transpose * Z.transpose) := by rw [Matrix.transpose_mul]
    _ ≤ rectGamma p Z.transpose := rectGamma_mul_left_le_of_integral p _ _ (fun i j => hA j i)
    _ = _ := rectGamma_transpose p Z

@[simp] theorem rectGamma_mul_integralGL_left {m n : ℕ} (B : IntegralGL p m)
    (Z : Matrix (Fin m) (Fin n) ℚ_[p]) :
    rectGamma p (rationalMatrix p B * Z) = rectGamma p Z := by
  apply le_antisymm
  · exact rectGamma_mul_left_le_of_integral p _ _ (fun i j => (B.val i j).property)
  · have h := rectGamma_mul_left_le_of_integral p (rationalMatrix p B⁻¹)
      (rationalMatrix p B * Z) (fun i j => (B⁻¹.val i j).property)
    simpa [← Matrix.mul_assoc] using h

@[simp] theorem rectGamma_mul_integralGL_right {m n : ℕ}
    (Z : Matrix (Fin m) (Fin n) ℚ_[p]) (C : IntegralGL p n) :
    rectGamma p (Z * rationalMatrix p C) = rectGamma p Z := by
  apply le_antisymm
  · exact rectGamma_mul_right_le_of_integral p _ _ (fun i j => (C.val i j).property)
  · have h := rectGamma_mul_right_le_of_integral p (Z * rationalMatrix p C)
      (rationalMatrix p C⁻¹) (fun i j => (C⁻¹.val i j).property)
    simpa [Matrix.mul_assoc] using h

/-- Rectangular gamma is a finite maximum of continuous minor norms. -/
theorem continuous_rectGamma (m n : ℕ) :
    Continuous (rectGamma p (m := m) (n := n)) := by
  have h : ∀ (r : Fin (min m n + 1)) (f : Fin r.val → Fin m) (g : Fin r.val → Fin n),
      Continuous (fun Z : Matrix (Fin m) (Fin n) ℚ_[p] => ‖(Z.submatrix f g).det‖₊) := by
    intro r f g
    exact (continuous_matrix (fun i j =>
      (continuous_apply (g j)).comp (continuous_apply (f i)))).matrix_det.nnnorm
  have h' := Continuous.finset_sup (s := Finset.univ) (fun (r : Fin (min m n + 1)) _ =>
    Continuous.finset_sup (s := Finset.univ) (fun (f : Fin r.val → Fin m) _ =>
      Continuous.finset_sup (s := Finset.univ) (fun (g : Fin r.val → Fin n) _ => h r f g)))
  convert h' using 1
  funext Z
  simp only [Finset.sup_apply]
  rfl

/-- A determinant bound by separate row and column weights, using the
ultrametric triangle inequality in the Leibniz expansion. -/
theorem det_nnnorm_le_row_col_prod {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ_[p])
    (a b : Fin r → ℝ≥0) (hM : ∀ i j, ‖M i j‖₊ ≤ a i * b j) :
    ‖M.det‖₊ ≤ (∏ i, a i) * ∏ j, b j := by
  rw [Matrix.det_apply']
  apply IsUltrametricDist.nnnorm_sum_le_of_forall_le
  intro σ hσ
  rw [nnnorm_mul, nnnorm_prod]
  have hs : ‖(↑(Equiv.Perm.sign σ) : ℚ_[p])‖₊ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  apply (mul_le_of_le_one_left (zero_le) hs).trans
  calc
    (∏ i, ‖M (σ i) i‖₊) ≤ ∏ i, (a (σ i) * b i) :=
      Finset.prod_le_prod (fun i _ => hM (σ i) i)
    _ = (∏ i, a i) * ∏ j, b j := by
      rw [Finset.prod_mul_distrib, Equiv.prod_comp σ]

/-- An injective selection of weights above one cannot exceed their full product. -/
theorem prod_comp_le_prod_of_one_le {m r : ℕ} (a : Fin m → ℝ≥0)
    (ha : ∀ i, 1 ≤ a i) (f : Fin r → Fin m) (hf : Function.Injective f) :
    (∏ i, a (f i)) ≤ ∏ j, a j := by
  calc
    _ = ∏ j ∈ Finset.univ.image f, a j :=
      (Finset.prod_image (fun _ _ _ _ h => hf h)).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      (fun j _ _ => ha j)

/-- Separate integral row and column bounds control every minor. -/
theorem rectGamma_le_row_col_prod {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ_[p])
    (a : Fin m → ℝ≥0) (b : Fin n → ℝ≥0)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hM : ∀ i j, ‖M i j‖₊ ≤ a i * b j) :
    rectGamma p M ≤ (∏ i, a i) * ∏ j, b j := by
  apply (rectGamma_le_iff p _ _).mpr
  intro r f g
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · exact (det_nnnorm_le_row_col_prod p (M.submatrix f g) (a ∘ f) (b ∘ g)
        (fun i j => hM (f i) (g j))).trans
        (mul_le_mul' (prod_comp_le_prod_of_one_le a ha f hf)
          (prod_comp_le_prod_of_one_le b hb g hg))
    · obtain ⟨i, j, hij, hgj⟩ : ∃ i j, i ≠ j ∧ g i = g j := by
        simpa only [Function.Injective, not_forall, exists_prop, and_comm] using hg
      have hz : (M.submatrix f g).det = 0 :=
        Matrix.det_zero_of_column_eq hij (fun k => by simp [hgj])
      rw [hz, nnnorm_zero]
      exact zero_le
  · obtain ⟨i, j, hij, hfj⟩ : ∃ i j, i ≠ j ∧ f i = f j := by
      simpa only [Function.Injective, not_forall, exists_prop, and_comm] using hf
    have hz : (M.submatrix f g).det = 0 :=
      Matrix.det_zero_of_row_eq hij (by funext k; simp [hfj])
    rw [hz, nnnorm_zero]
    exact zero_le

end PadicHua
