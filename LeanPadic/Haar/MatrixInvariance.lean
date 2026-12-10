module

public import LeanPadic.Conventions
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Additive matrix Haar invariance under integral changes of basis, §1.2,
pp. 3–4 of arXiv:2009.04762v2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

@[simp] theorem rationalMatrix_one (N : ℕ) :
    rationalMatrix p (1 : IntegralGL p N) = 1 := by
  exact map_one (PadicInt.Coe.ringHom.mapMatrix)

@[simp] theorem rationalMatrix_mul {N : ℕ} (B C : IntegralGL p N) :
    rationalMatrix p (B * C) = rationalMatrix p B * rationalMatrix p C := by
  exact map_mul (PadicInt.Coe.ringHom.mapMatrix) B.val C.val

@[simp] theorem rationalMatrix_inv_mul {N : ℕ} (B : IntegralGL p N) :
    rationalMatrix p B⁻¹ * rationalMatrix p B = 1 := by
  rw [← rationalMatrix_mul, inv_mul_cancel, rationalMatrix_one]

@[simp] theorem rationalMatrix_mul_inv {N : ℕ} (B : IntegralGL p N) :
    rationalMatrix p B * rationalMatrix p B⁻¹ = 1 := by
  rw [← rationalMatrix_mul, mul_inv_cancel, rationalMatrix_one]

/-- The finite action, bundled with its inverse and additivity. -/
def finiteActionAddEquiv {N : ℕ} (B C : IntegralGL p N) : FinMat p N ≃+ FinMat p N where
  toFun := finiteAction p B C
  invFun := finiteAction p B⁻¹ C⁻¹
  left_inv Z := by
    simp only [finiteAction, inv_inv]
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc (rationalMatrix p B⁻¹)]
  right_inv Z := by
    simp only [finiteAction, inv_inv]
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc (rationalMatrix p B)]
  map_add' Z W := by simp only [finiteAction, Matrix.mul_add, Matrix.add_mul]

theorem continuous_finiteAction {N : ℕ} (B C : IntegralGL p N) :
    Continuous (finiteAction p B C) := by
  exact (continuous_const.mul continuous_id).mul continuous_const

instance matrixHaar_isAddHaarMeasure (N : ℕ) : Measure.IsAddHaarMeasure (matrixHaar p N) := by
  have : Measure.IsAddHaarMeasure (scalarHaar p) := by
    unfold scalarHaar
    infer_instance
  have h : Measure.IsAddHaarMeasure
      (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => scalarHaar p))) := by
    infer_instance
  exact h

/-- Integral matrices are closed under the finite action. -/
theorem finiteAction_norm_le_one {N : ℕ} (B C : IntegralGL p N) (Z : FinMat p N)
    (hZ : ∀ i j, ‖Z i j‖ ≤ 1) : ∀ i j, ‖finiteAction p B C Z i j‖ ≤ 1 := by
  let A : Matrix (Fin N) (Fin N) ℤ_[p] := fun i j => ⟨Z i j, hZ i j⟩
  have hA : PadicInt.Coe.ringHom.mapMatrix A = Z := rfl
  have h : finiteAction p B C Z =
      PadicInt.Coe.ringHom.mapMatrix (B.val * A * C⁻¹.val) := by
    rw [map_mul, map_mul, hA]
    rfl
  rw [h]
  intro i j
  exact (B.val * A * C⁻¹.val) i j |>.property

/-- The integral matrix unit ball is preserved in both directions. -/
theorem finiteAction_preimage_integral {N : ℕ} (B C : IntegralGL p N) :
    (finiteAction p B C) ⁻¹' {Z | ∀ i j, ‖Z i j‖ ≤ 1} =
      {Z | ∀ i j, ‖Z i j‖ ≤ 1} := by
  ext Z
  constructor
  · intro hZ
    have h := finiteAction_norm_le_one p B⁻¹ C⁻¹ (finiteAction p B C Z) hZ
    have hinv := (finiteActionAddEquiv p B C).left_inv Z
    change finiteAction p B⁻¹ C⁻¹ (finiteAction p B C Z) = Z at hinv
    rwa [hinv] at h
  · exact finiteAction_norm_le_one p B C Z

/-- Additive Haar measure on finite matrices is invariant under integral changes
of basis, with no determinant or dimension restriction. -/
theorem matrixHaar_map_finiteAction {N : ℕ} (B C : IntegralGL p N) :
    (matrixHaar p N).map (finiteAction p B C) = matrixHaar p N := by
  have : LocallyCompactSpace (FinMat p N) :=
    inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → ℚ_[p]))
  have : SecondCountableTopology (FinMat p N) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℚ_[p]))
  let e := finiteActionAddEquiv p B C
  have he : Continuous e := continuous_finiteAction p B C
  have he' : Continuous e.symm := continuous_finiteAction p B⁻¹ C⁻¹
  have : Measure.IsAddHaarMeasure ((matrixHaar p N).map e) :=
    e.isAddHaarMeasure_map (matrixHaar p N) he he'
  have hs : MeasurableSet {Z : FinMat p N | ∀ i j, ‖Z i j‖ ≤ 1} := by
    measurability
  have hmass : (matrixHaar p N).map e {Z | ∀ i j, ‖Z i j‖ ≤ 1} = 1 := by
    rw [Measure.map_apply he.measurable hs]
    change matrixHaar p N ((finiteAction p B C) ⁻¹' {Z | ∀ i j, ‖Z i j‖ ≤ 1}) = 1
    rw [finiteAction_preimage_integral, additiveHaarNormalization]
  have hsmul := Measure.isAddLeftInvariant_eq_smul ((matrixHaar p N).map e) (matrixHaar p N)
  have hc := congrArg (fun μ : Measure (FinMat p N) => μ {Z | ∀ i j, ‖Z i j‖ ≤ 1}) hsmul
  simp only [hmass, Measure.smul_apply, additiveHaarNormalization, ENNReal.smul_def, smul_eq_mul,
    mul_one] at hc
  have hc' : Measure.addHaarScalarFactor ((matrixHaar p N).map e) (matrixHaar p N) = 1 := by
    exact ENNReal.coe_inj.mp hc.symm
  rw [hc', one_smul] at hsmul
  exact hsmul

end PadicHua
