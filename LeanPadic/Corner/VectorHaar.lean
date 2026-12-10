module

public import LeanPadic.Haar.MatrixInvariance

/-! Product additive Haar measure on columns is invariant under integral row operations.
This is the vector form of the additive Haar invariance used in §1.2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Integral row operations as an additive equivalence on columns. -/
def integralMulVecAddEquiv {m : ℕ} (B : IntegralGL p m) :
    (Fin m → ℚ_[p]) ≃+ (Fin m → ℚ_[p]) where
  toFun := (rationalMatrix p B).mulVec
  invFun := (rationalMatrix p B⁻¹).mulVec
  left_inv u := by simp [Matrix.mulVec_mulVec]
  right_inv u := by simp [Matrix.mulVec_mulVec]
  map_add' u v := Matrix.mulVec_add _ _ _

theorem continuous_integralMulVec {m : ℕ} (B : IntegralGL p m) :
    Continuous ((rationalMatrix p B).mulVec) :=
  continuous_const.matrix_mulVec continuous_id

/-- The additive homeomorphism induced by an integral change of basis. -/
def integralMulVecContinuousAddEquiv {m : ℕ} (B : IntegralGL p m) :
    (Fin m → ℚ_[p]) ≃ₜ+ (Fin m → ℚ_[p]) where
  __ := integralMulVecAddEquiv p B
  continuous_toFun := continuous_integralMulVec p B
  continuous_invFun := continuous_integralMulVec p B⁻¹

/-- The unit product ball has mass one, also in dimension zero. -/
theorem vectorHaarNormalization (m : ℕ) :
    (Measure.pi (fun _ : Fin m => scalarHaar p)) {u | ∀ i, ‖u i‖ ≤ 1} = 1 := by
  have hset : {u : Fin m → ℚ_[p] | ∀ i, ‖u i‖ ≤ 1} =
      Set.univ.pi (fun _ : Fin m => {x : ℚ_[p] | ‖x‖ ≤ 1}) := by
    ext u
    simp
  rw [hset, Measure.pi_pi]
  simp

theorem integralMulVec_norm_le_one {m : ℕ} (B : IntegralGL p m)
    (u : Fin m → ℚ_[p]) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∀ i, ‖(rationalMatrix p B).mulVec u i‖ ≤ 1 := by
  let v : Fin m → ℤ_[p] := fun i => ⟨u i, hu i⟩
  have h : (rationalMatrix p B).mulVec u =
      fun i => ((B.val.mulVec v i : ℤ_[p]) : ℚ_[p]) := by
    ext i
    exact (RingHom.map_mulVec PadicInt.Coe.ringHom B.val v i).symm
  rw [h]
  exact fun i => (B.val.mulVec v i).property

theorem integralMulVec_preimage_integral {m : ℕ} (B : IntegralGL p m) :
    ((rationalMatrix p B).mulVec) ⁻¹' {u | ∀ i, ‖u i‖ ≤ 1} =
      {u | ∀ i, ‖u i‖ ≤ 1} := by
  ext u
  constructor
  · intro hu
    have h := integralMulVec_norm_le_one p B⁻¹ ((rationalMatrix p B).mulVec u) hu
    have hinv := (integralMulVecAddEquiv p B).left_inv u
    change (rationalMatrix p B⁻¹).mulVec ((rationalMatrix p B).mulVec u) = u at hinv
    rwa [hinv] at h
  · exact integralMulVec_norm_le_one p B u

/-- Product scalar Haar measure is invariant under integral row operations. -/
theorem vectorHaar_map_integralMulVec {m : ℕ} (B : IntegralGL p m) :
    (Measure.pi (fun _ : Fin m => scalarHaar p)).map
      ((rationalMatrix p B).mulVec) = Measure.pi (fun _ : Fin m => scalarHaar p) := by
  let μ := Measure.pi (fun _ : Fin m => scalarHaar p)
  have : Measure.IsAddHaarMeasure (scalarHaar p) := by
    unfold scalarHaar
    infer_instance
  have : Measure.IsAddHaarMeasure μ := by dsimp [μ]; infer_instance
  let e := integralMulVecAddEquiv p B
  have he : Continuous e := continuous_integralMulVec p B
  have he' : Continuous e.symm := continuous_integralMulVec p B⁻¹
  have : Measure.IsAddHaarMeasure (μ.map e) := e.isAddHaarMeasure_map μ he he'
  have hs : MeasurableSet {u : Fin m → ℚ_[p] | ∀ i, ‖u i‖ ≤ 1} := by measurability
  have hmass : μ.map e {u | ∀ i, ‖u i‖ ≤ 1} = 1 := by
    rw [Measure.map_apply he.measurable hs]
    change μ (((rationalMatrix p B).mulVec) ⁻¹' {u | ∀ i, ‖u i‖ ≤ 1}) = 1
    rw [integralMulVec_preimage_integral]
    exact vectorHaarNormalization p m
  have hsmul := Measure.isAddLeftInvariant_eq_smul (μ.map e) μ
  have hc := congrArg (fun ν : Measure (Fin m → ℚ_[p]) => ν {u | ∀ i, ‖u i‖ ≤ 1}) hsmul
  have hn : μ {u | ∀ i, ‖u i‖ ≤ 1} = 1 := vectorHaarNormalization p m
  simp only [hmass, Measure.smul_apply, hn, ENNReal.smul_def, smul_eq_mul, mul_one] at hc
  have hc' : Measure.addHaarScalarFactor (μ.map e) μ = 1 := ENNReal.coe_inj.mp hc.symm
  rw [hc', one_smul] at hsmul
  exact hsmul

theorem measurePreserving_integralMulVec {m : ℕ} (B : IntegralGL p m) :
    MeasurePreserving ((rationalMatrix p B).mulVec)
      (Measure.pi (fun _ : Fin m => scalarHaar p))
      (Measure.pi (fun _ : Fin m => scalarHaar p)) :=
  ⟨(continuous_integralMulVec p B).measurable, vectorHaar_map_integralMulVec p B⟩

end PadicHua
