module

public import LeanPadic.Corner.DiagonalFiber
public import LeanPadic.Infinite.Action
public import LeanPadic.Corner.VectorHaar
public import LeanPadic.Corner.RectangularSmith
public import LeanPadic.Corner.SupportedDiagonal

/-! Compatibility of adding a column with integral row and column operations. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical BigOperators NNReal ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem continuous_appendColumn (m n : ℕ) :
    Continuous (fun z : Matrix (Fin m) (Fin n) ℚ_[p] × (Fin m → ℚ_[p]) =>
      appendColumn p z.1 z.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [appendColumn_last]
    fun_prop
  · simp only [appendColumn_castSucc]
    fun_prop

theorem appendColumn_mul_left {m n : ℕ} (B : FinMat p m)
    (A : Matrix (Fin m) (Fin n) ℚ_[p]) (u : Fin m → ℚ_[p]) :
    appendColumn p (B * A) (B.mulVec u) = B * appendColumn p A u := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply]

@[simp] theorem rationalMatrix_pad_one_ll {n : ℕ} (C : IntegralGL p n) (i j : Fin n) :
    rationalMatrix p (padIntegralGL p 1 C) i.castSucc j.castSucc = rationalMatrix p C i j := by
  exact rationalMatrix_pad_ll p C i j

@[simp] theorem rationalMatrix_pad_one_lr {n : ℕ} (C : IntegralGL p n) (i : Fin n) :
    rationalMatrix p (padIntegralGL p 1 C) i.castSucc (Fin.last n) = 0 := by
  exact rationalMatrix_pad_lr p C i (0 : Fin 1)

@[simp] theorem rationalMatrix_pad_one_rl {n : ℕ} (C : IntegralGL p n) (j : Fin n) :
    rationalMatrix p (padIntegralGL p 1 C) (Fin.last n) j.castSucc = 0 := by
  exact rationalMatrix_pad_rl p C (0 : Fin 1) j

@[simp] theorem rationalMatrix_pad_one_rr {n : ℕ} (C : IntegralGL p n) :
    rationalMatrix p (padIntegralGL p 1 C) (Fin.last n) (Fin.last n) = 1 := by
  calc
    _ = (1 : Matrix (Fin 1) (Fin 1) ℚ_[p]) 0 0 := rationalMatrix_pad_rr p C 0 0
    _ = 1 := by simp

theorem appendColumn_mul_integralGL_right {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ_[p]) (u : Fin m → ℚ_[p]) (C : IntegralGL p n) :
    appendColumn p (A * rationalMatrix p C) u =
      appendColumn p A u * rationalMatrix p (padIntegralGL p 1 C) := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

/-- An actual row/column basis change takes the vector fiber to the row-changed
fiber, and does not alter its gamma. -/
theorem rectGamma_appendColumn_basis_change {m n : ℕ} (B : IntegralGL p m)
    (C : IntegralGL p n) (A : Matrix (Fin m) (Fin n) ℚ_[p]) (u : Fin m → ℚ_[p]) :
    rectGamma p (appendColumn p (rationalMatrix p B * A * rationalMatrix p C)
      ((rationalMatrix p B).mulVec u)) = rectGamma p (appendColumn p A u) := by
  rw [appendColumn_mul_integralGL_right, appendColumn_mul_left,
    rectGamma_mul_integralGL_right, rectGamma_mul_integralGL_left]

theorem measurable_rectGamma_rpow (m n : ℕ) (t : ℝ) :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℚ_[p] =>
      ENNReal.ofReal ((rectGamma p A : ℝ) ^ t)) := by
  apply Continuous.measurable
  apply ENNReal.continuous_ofReal.comp
  apply (NNReal.continuous_coe.comp (continuous_rectGamma p m n)).rpow_const
  intro A
  apply Or.inl
  have h : (1 : ℝ) ≤ (rectGamma p A : ℝ) := by exact_mod_cast one_le_rectGamma p A
  exact (lt_of_lt_of_le zero_lt_one h).ne'

/-- Genuine change of variables in the vector fiber under integral bases. -/
theorem column_lintegral_basis_change {m n : ℕ} (B : IntegralGL p m)
    (C : IntegralGL p n) (A : Matrix (Fin m) (Fin n) ℚ_[p]) (t : ℝ) :
    (∫⁻ u : Fin m → ℚ_[p], ENNReal.ofReal
      ((rectGamma p (appendColumn p (rationalMatrix p B * A * rationalMatrix p C) u) : ℝ) ^ (-t))
      ∂Measure.pi (fun _ : Fin m => scalarHaar p)) =
    ∫⁻ u : Fin m → ℚ_[p], ENNReal.ofReal
      ((rectGamma p (appendColumn p A u) : ℝ) ^ (-t))
      ∂Measure.pi (fun _ : Fin m => scalarHaar p) := by
  have hc : Measurable (fun u : Fin m → ℚ_[p] =>
      appendColumn p (rationalMatrix p B * A * rationalMatrix p C) u) :=
    (continuous_appendColumn p m n).measurable.comp (measurable_const.prodMk measurable_id)
  have hf := (measurable_rectGamma_rpow p m (n + 1) (-t)).comp hc
  have h := (measurePreserving_integralMulVec p B).lintegral_comp hf
  simpa only [Function.comp_apply, rectGamma_appendColumn_basis_change] using h.symm

/-- Evaluated column fiber as soon as a concrete rectangular integral
basis decomposition is supplied. All analytic inputs are checked. -/
theorem appendColumn_lintegral_of_diagonal_decomposition {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℚ_[p]) (B : IntegralGL p m) (C : IntegralGL p n)
    (d : Fin m → ℚ_[p])
    (hA : A = rationalMatrix p B *
      rectDiagonal (n := n) d * rationalMatrix p C)
    (t : ℝ) (ht : (m : ℝ) < t) :
    (∫⁻ u : Fin m → ℚ_[p], ENNReal.ofReal
      ((rectGamma p (appendColumn p A u) : ℝ) ^ (-t))
      ∂Measure.pi (fun _ : Fin m => scalarHaar p)) =
      ENNReal.ofReal ((rectGamma p A : ℝ) ^ (1 - t)) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ ((m : ℝ) - t))) := by
  have hgamma : (rectGamma p A : ℝ) = ∏ i, max 1 ‖d i‖ := by
    rw [hA, rectGamma_mul_integralGL_right, rectGamma_mul_integralGL_left]
    change (rectGamma p (fun (i : Fin m) (j : Fin n) => if i.val = j.val then d i else 0) : ℝ) = _
    rw [rectGamma_rectangular_diagonal p hmn]
    simp only [NNReal.coe_prod, NNReal.coe_max, NNReal.coe_one, coe_nnnorm]
  rw [hgamma, hA, column_lintegral_basis_change]
  exact diagonalColumn_lintegral p hmn d t ht

/-- The rectangular Hua column integral, including singular matrices and
zero-dimensional row spaces. -/
theorem appendColumn_lintegral {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℚ_[p]) (t : ℝ) (ht : (m : ℝ) < t) :
    (∫⁻ u : Fin m → ℚ_[p], ENNReal.ofReal
      ((rectGamma p (appendColumn p A u) : ℝ) ^ (-t))
      ∂Measure.pi (fun _ : Fin m => scalarHaar p)) =
      ENNReal.ofReal ((rectGamma p A : ℝ) ^ (1 - t)) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ ((m : ℝ) - t))) := by
  obtain ⟨B, C, d, hA⟩ := exists_field_rectangular_diagonal_decomposition p hmn A
  exact appendColumn_lintegral_of_diagonal_decomposition p hmn A B C d hA t ht

/-- The column integral for any rectangular supported diagonal decomposition. -/
theorem appendColumn_lintegral_of_supported_diagonal_decomposition {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ_[p]) (B : IntegralGL p m) (C : IntegralGL p n)
    (d : Fin m → ℚ_[p]) (hd : ∀ j, n ≤ j.val → d j = 0)
    (hA : A = rationalMatrix p B * rectDiagonal (n := n) d * rationalMatrix p C)
    (t : ℝ) (ht : (m : ℝ) < t) :
    (∫⁻ u : Fin m → ℚ_[p], ENNReal.ofReal
      ((rectGamma p (appendColumn p A u) : ℝ) ^ (-t))
      ∂Measure.pi (fun _ : Fin m => scalarHaar p)) =
      ENNReal.ofReal ((rectGamma p A : ℝ) ^ (1 - t)) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ ((m : ℝ) - t))) := by
  have hgamma : (rectGamma p A : ℝ) = ∏ i, max 1 ‖d i‖ := by
    rw [hA, rectGamma_mul_integralGL_right, rectGamma_mul_integralGL_left]
    change (rectGamma p (Matrix.of (fun (i : Fin m) (j : Fin n) =>
      if i.val = j.val then d i else 0)) : ℝ) = _
    rw [rectGamma_supported_diagonal p d hd]
    simp only [NNReal.coe_prod, NNReal.coe_max, NNReal.coe_one, coe_nnnorm]
  rw [hgamma, hA, column_lintegral_basis_change]
  exact diagonalColumn_lintegral_supported p d hd t ht

/-- The full rectangular Hua column integral, without dimension or rank
restrictions on the fixed matrix. -/
theorem appendColumn_lintegral_all {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ_[p]) (t : ℝ) (ht : (m : ℝ) < t) :
    (∫⁻ u : Fin m → ℚ_[p], ENNReal.ofReal
      ((rectGamma p (appendColumn p A u) : ℝ) ^ (-t))
      ∂Measure.pi (fun _ : Fin m => scalarHaar p)) =
      ENNReal.ofReal ((rectGamma p A : ℝ) ^ (1 - t)) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ ((m : ℝ) - t))) := by
  obtain ⟨B, C, d, hd, hA⟩ := exists_supported_rectangular_diagonal_decomposition p A
  exact appendColumn_lintegral_of_supported_diagonal_decomposition p A B C d hd hA t ht

end PadicHua
