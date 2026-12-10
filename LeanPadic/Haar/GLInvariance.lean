module

public import LeanPadic.Haar.GLNormalization
public import LeanPadic.Haar.ScalarScaling
public import LeanPadic.Singular.NormalForm

/-! Left and right invariance of the concrete multiplicative Haar density. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal BigOperators NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Left multiplication by a field matrix unit, as an additive equivalence. -/
def matrixMulLeftAddEquiv {N : ℕ} (B : (FinMat p N)ˣ) : FinMat p N ≃+ FinMat p N where
  toFun Z := B.val * Z
  invFun Z := B.inv * Z
  left_inv Z := by simp [← Matrix.mul_assoc]
  right_inv Z := by simp [← Matrix.mul_assoc]
  map_add' Z W := Matrix.mul_add _ _ _

/-- The scalar preimage of the unit ball has mass the inverse scalar norm. -/
theorem scalarHaar_mul_unitBall (a : ℚ_[p]) (ha : a ≠ 0) :
    scalarHaar p {x | ‖a * x‖ ≤ 1} = ((‖a‖₊⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have h := congrArg (fun μ : Measure ℚ_[p] => μ {x | ‖x‖ ≤ 1}) (scalarHaar_map_mul p a ha)
  rw [Measure.map_apply (by fun_prop) (by measurability), Measure.smul_apply,
    scalarHaar_norm_le_one, ENNReal.smul_def, smul_eq_mul, mul_one] at h
  exact h

/-- A diagonal change of rows scales additive matrix Haar by the inverse
N-th power of the diagonal determinant norm. -/
theorem matrixHaar_map_diagonal_left {N : ℕ} (d : Fin N → ℚ_[p]) (hd : ∀ i, d i ≠ 0) :
    (matrixHaar p N).map (fun Z => Matrix.diagonal d * Z) =
      (‖(Matrix.diagonal d).det‖₊⁻¹ ^ N) • matrixHaar p N := by
  let D : (FinMat p N)ˣ :=
    ⟨Matrix.diagonal d, Matrix.diagonal (fun i => (d i)⁻¹), by
      rw [Matrix.diagonal_mul_diagonal]; simp [hd], by
      rw [Matrix.diagonal_mul_diagonal]; simp [hd]⟩
  let e := matrixMulLeftAddEquiv p D
  let c : ℝ≥0 := ∏ i : Fin N, ‖d i‖₊⁻¹ ^ N
  have he : Continuous e := continuous_const.mul continuous_id
  have he' : Continuous e.symm := continuous_const.mul continuous_id
  have : Measure.IsAddHaarMeasure ((matrixHaar p N).map e) :=
    e.isAddHaarMeasure_map (matrixHaar p N) he he'
  have : LocallyCompactSpace (FinMat p N) := inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → ℚ_[p]))
  have : SecondCountableTopology (FinMat p N) := inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℚ_[p]))
  have hm : (matrixHaar p N).map e {Z | ∀ i j, ‖Z i j‖ ≤ 1} = (c : ℝ≥0∞) := by
    rw [Measure.map_apply he.measurable (by measurability)]
    have h : (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => scalarHaar p)))
        {Z : Fin N → Fin N → ℚ_[p] | ∀ i j, ‖d i * Z i j‖ ≤ 1} = (c : ℝ≥0∞) := by
      have hset : {Z : Fin N → Fin N → ℚ_[p] | ∀ i j, ‖d i * Z i j‖ ≤ 1} =
          Set.univ.pi (fun i => Set.univ.pi (fun _ : Fin N => {x | ‖d i * x‖ ≤ 1})) := by
        ext Z
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      rw [hset, Measure.pi_pi]
      simp only [Measure.pi_pi, scalarHaar_mul_unitBall p _ (hd _), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, c, ENNReal.ofNNReal_finsetProd, ENNReal.coe_pow]
    have hpre : e ⁻¹' {Z | ∀ i j, ‖Z i j‖ ≤ 1} =
        {Z | ∀ i j, ‖d i * Z i j‖ ≤ 1} := by
      ext Z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      change (∀ i j, ‖(Matrix.diagonal d * Z) i j‖ ≤ 1) ↔ _
      simp only [Matrix.diagonal_mul]
    rw [hpre]
    exact h
  have h := Measure.isAddLeftInvariant_eq_smul ((matrixHaar p N).map e) (matrixHaar p N)
  have hc := congrArg (fun μ : Measure (FinMat p N) => μ {Z | ∀ i j, ‖Z i j‖ ≤ 1}) h
  simp only [hm, Measure.smul_apply, additiveHaarNormalization, ENNReal.smul_def,
    smul_eq_mul, mul_one] at hc
  have hf : Measure.addHaarScalarFactor ((matrixHaar p N).map e) (matrixHaar p N) = c :=
    ENNReal.coe_inj.mp hc.symm
  rw [hf] at h
  have hdet : c = ‖(Matrix.diagonal d).det‖₊⁻¹ ^ N := by
    simp only [c, Matrix.det_diagonal, nnnorm_prod, Finset.prod_inv_distrib, Finset.prod_pow]
  rw [hdet] at h
  exact h

/-- Integral changes of rows preserve additive matrix Haar. -/
theorem matrixHaar_map_integral_mul_left {N : ℕ} (B : IntegralGL p N) :
    (matrixHaar p N).map (fun Z => rationalMatrix p B * Z) = matrixHaar p N := by
  have hf : finiteAction p B 1 = (fun Z => rationalMatrix p B * Z) := by
    funext Z
    simp [finiteAction]
  rw [← hf]
  exact matrixHaar_map_finiteAction p B 1

/-- Left multiplication by any field matrix unit scales additive matrix Haar
by the inverse N-th power of its determinant norm. -/
theorem matrixHaar_map_mul_left {N : ℕ} (B : (FinMat p N)ˣ) :
    (matrixHaar p N).map (fun Z => B.val * Z) = ‖B.val.det‖₊⁻¹ ^ N • matrixHaar p N := by
  obtain ⟨U, V, d, hB⟩ := exists_field_diagonal_decomposition p B.val
  have hdetB : B.val.det ≠ 0 := (Matrix.isUnits_det_units B).ne_zero
  have hdetD : (Matrix.diagonal d).det ≠ 0 := by
    intro h
    apply hdetB
    rw [hB, Matrix.det_mul, Matrix.det_mul, h, mul_zero, zero_mul]
  have hd : ∀ i, d i ≠ 0 := by
    intro i hi
    apply hdetD
    rw [Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hnorm : ‖B.val.det‖₊ = ‖(Matrix.diagonal d).det‖₊ := by
    apply NNReal.coe_injective
    simp only [coe_nnnorm]
    rw [hB, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul,
      norm_det_rationalMatrix, norm_det_rationalMatrix, one_mul, mul_one]
  have hfun : (fun Z : FinMat p N => B.val * Z) =
      (fun Z => rationalMatrix p U * Z) ∘
        ((fun Z => Matrix.diagonal d * Z) ∘ (fun Z => rationalMatrix p V * Z)) := by
    funext Z
    rw [hB]
    simp only [Function.comp_apply, Matrix.mul_assoc]
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), matrixHaar_map_integral_mul_left,
    matrixHaar_map_diagonal_left p d hd, Measure.map_smul _ (by fun_prop),
    matrixHaar_map_integral_mul_left, hnorm]

private abbrev glDensity (N : ℕ) (Z : FinMat p N) : ℝ≥0∞ :=
  if Z.det = 0 then 0 else ENNReal.ofReal
    ((qPochhammer (q p) (q p) N)⁻¹ * ‖Z.det‖ ^ (-(N : ℤ)))

private theorem glDensity_mul_left {N : ℕ} (B : (FinMat p N)ˣ) (Z : FinMat p N) :
    glDensity p N (B.val * Z) =
      ((‖B.val.det‖₊⁻¹ ^ N : ℝ≥0) : ℝ≥0∞) * glDensity p N Z := by
  have hB : B.val.det ≠ 0 := (Matrix.isUnits_det_units B).ne_zero
  by_cases hZ : Z.det = 0
  · simp [glDensity, Matrix.det_mul, hZ]
  · have hBZ : (B.val * Z).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hB hZ
    unfold glDensity
    rw [ite_eq_right hBZ, ite_eq_right hZ, Matrix.det_mul, norm_mul]
    have hreal : (qPochhammer (q p) (q p) N)⁻¹ *
        (‖B.val.det‖ * ‖Z.det‖) ^ (-(N : ℤ)) =
        ‖B.val.det‖ ^ (-(N : ℤ)) *
          ((qPochhammer (q p) (q p) N)⁻¹ * ‖Z.det‖ ^ (-(N : ℤ))) := by
      rw [mul_zpow]
      ring
    rw [hreal, ENNReal.ofReal_mul (zpow_nonneg (norm_nonneg _) _)]
    congr 1
    have hn : ‖B.val.det‖ ^ (-(N : ℤ)) = ((‖B.val.det‖₊⁻¹ ^ N : ℝ≥0) : ℝ) := by
      simp [zpow_neg, zpow_natCast, inv_pow]
    rw [hn, ENNReal.ofReal_coe_nnreal]

/-- The concrete multiplicative Haar density is invariant under arbitrary
invertible changes of rows over the field. -/
theorem glHaar_map_mul_left {N : ℕ} (B : (FinMat p N)ˣ) :
    (glHaar p N).map (fun Z => B.val * Z) = glHaar p N := by
  let e := matrixMulLeftAddEquiv p B
  have he : Continuous e := continuous_const.mul continuous_id
  have he' : Continuous e.symm := continuous_const.mul continuous_id
  let eh : FinMat p N ≃ₜ FinMat p N := ⟨e.toEquiv, he, he'⟩
  have hemb : MeasurableEmbedding (fun Z => B.val * Z) := eh.measurableEmbedding
  have hm : Measurable (fun Z : FinMat p N => B.val * Z) := he.measurable
  let c : ℝ≥0 := ‖B.val.det‖₊⁻¹ ^ N
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    apply ENNReal.coe_ne_zero.mpr
    exact pow_ne_zero _ (inv_ne_zero (nnnorm_ne_zero_iff.mpr (Matrix.isUnits_det_units B).ne_zero))
  have hbase : (matrixHaar p N).map (fun Z => B.val * Z) = (c : ℝ≥0∞) • matrixHaar p N := by
    rw [Measure.coe_nnreal_smul]
    exact matrixHaar_map_mul_left p B
  ext t ht
  rw [Measure.map_apply hm ht]
  change (matrixHaar p N).withDensity (glDensity p N) ((fun Z => B.val * Z) ⁻¹' t) =
    (matrixHaar p N).withDensity (glDensity p N) t
  rw [withDensity_apply _ (hm ht), withDensity_apply _ ht,
    ← lintegral_indicator (hm ht), ← lintegral_indicator ht]
  have hint := hemb.lintegral_map (μ := matrixHaar p N) (t.indicator (glDensity p N))
  have hfun : (fun Z => t.indicator (glDensity p N) (B.val * Z)) =
      fun Z => (c : ℝ≥0∞) * (((fun Z => B.val * Z) ⁻¹' t).indicator (glDensity p N) Z) := by
    funext Z
    by_cases hZ : B.val * Z ∈ t
    · rw [Set.indicator_of_mem hZ,
        Set.indicator_of_mem (show Z ∈ (fun Z => B.val * Z) ⁻¹' t from hZ)]
      exact glDensity_mul_left p B Z
    · rw [Set.indicator_of_notMem hZ,
        Set.indicator_of_notMem (show Z ∉ (fun Z => B.val * Z) ⁻¹' t from hZ), mul_zero]
  rw [hbase, lintegral_smul_measure, hfun, lintegral_const_mul' _ _ ENNReal.coe_ne_top] at hint
  apply (ENNReal.mul_left_inj hc0 ENNReal.coe_ne_top).mp
  simpa only [smul_eq_mul, mul_comm] using hint.symm

/-- Transposition, as an additive equivalence of matrix coordinates. -/
def matrixTransposeAddEquiv (N : ℕ) : FinMat p N ≃+ FinMat p N where
  toFun := Matrix.transpose
  invFun := Matrix.transpose
  left_inv := Matrix.transpose_transpose
  right_inv := Matrix.transpose_transpose
  map_add' := Matrix.transpose_add

theorem continuous_matrixTranspose (N : ℕ) : Continuous (Matrix.transpose : FinMat p N → FinMat p N) := by
  exact continuous_matrix (fun i j => (continuous_apply i).comp (continuous_apply j))

/-- Additive matrix Haar is invariant under transposition. -/
theorem matrixHaar_map_transpose (N : ℕ) :
    (matrixHaar p N).map Matrix.transpose = matrixHaar p N := by
  let e := matrixTransposeAddEquiv p N
  have he : Continuous e := continuous_matrixTranspose p N
  have he' : Continuous e.symm := continuous_matrixTranspose p N
  have : Measure.IsAddHaarMeasure ((matrixHaar p N).map e) :=
    e.isAddHaarMeasure_map (matrixHaar p N) he he'
  have : LocallyCompactSpace (FinMat p N) := inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → ℚ_[p]))
  have : SecondCountableTopology (FinMat p N) := inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℚ_[p]))
  have hm : (matrixHaar p N).map e {Z | ∀ i j, ‖Z i j‖ ≤ 1} = 1 := by
    rw [Measure.map_apply he.measurable (by measurability)]
    have hpre : e ⁻¹' {Z | ∀ i j, ‖Z i j‖ ≤ 1} = {Z | ∀ i j, ‖Z i j‖ ≤ 1} := by
      ext Z
      change (∀ i j, ‖Z j i‖ ≤ 1) ↔ ∀ i j, ‖Z i j‖ ≤ 1
      exact forall_comm
    rw [hpre, additiveHaarNormalization]
  have h := Measure.isAddLeftInvariant_eq_smul ((matrixHaar p N).map e) (matrixHaar p N)
  have hc := congrArg (fun μ : Measure (FinMat p N) => μ {Z | ∀ i j, ‖Z i j‖ ≤ 1}) h
  simp only [hm, Measure.smul_apply, additiveHaarNormalization, ENNReal.smul_def,
    smul_eq_mul, mul_one] at hc
  have hf : Measure.addHaarScalarFactor ((matrixHaar p N).map e) (matrixHaar p N) = 1 :=
    ENNReal.coe_inj.mp hc.symm
  rw [hf, one_smul] at h
  exact h

/-- The concrete multiplicative Haar density is invariant under transposition. -/
theorem glHaar_map_transpose (N : ℕ) : (glHaar p N).map Matrix.transpose = glHaar p N := by
  let e := matrixTransposeAddEquiv p N
  have he : Continuous e := continuous_matrixTranspose p N
  have he' : Continuous e.symm := continuous_matrixTranspose p N
  let eh : FinMat p N ≃ₜ FinMat p N := ⟨e.toEquiv, he, he'⟩
  have hm : Measurable (Matrix.transpose : FinMat p N → FinMat p N) := he.measurable
  have hemb : MeasurableEmbedding (Matrix.transpose : FinMat p N → FinMat p N) := eh.measurableEmbedding
  ext t ht
  rw [Measure.map_apply hm ht]
  change (matrixHaar p N).withDensity (glDensity p N) (Matrix.transpose ⁻¹' t) =
    (matrixHaar p N).withDensity (glDensity p N) t
  rw [withDensity_apply _ (hm ht), withDensity_apply _ ht,
    ← lintegral_indicator (hm ht), ← lintegral_indicator ht]
  have hint := hemb.lintegral_map (μ := matrixHaar p N) (t.indicator (glDensity p N))
  rw [matrixHaar_map_transpose] at hint
  have hfun : (fun Z => t.indicator (glDensity p N) Z.transpose) =
      fun Z => (Matrix.transpose ⁻¹' t).indicator (glDensity p N) Z := by
    funext Z
    by_cases hZ : Z.transpose ∈ t
    · rw [Set.indicator_of_mem hZ, Set.indicator_of_mem (show Z ∈ Matrix.transpose ⁻¹' t from hZ)]
      simp only [glDensity, Matrix.det_transpose]
    · rw [Set.indicator_of_notMem hZ, Set.indicator_of_notMem (show Z ∉ Matrix.transpose ⁻¹' t from hZ)]
  rw [hfun] at hint
  exact hint.symm

/-- The concrete multiplicative Haar density is invariant under arbitrary
invertible changes of columns over the field. -/
theorem glHaar_map_mul_right {N : ℕ} (B : (FinMat p N)ˣ) :
    (glHaar p N).map (fun Z => Z * B.val) = glHaar p N := by
  let Bt : (FinMat p N)ˣ :=
    ⟨B.val.transpose, B.inv.transpose, by
      rw [← Matrix.transpose_mul, B.inv_val, Matrix.transpose_one], by
      rw [← Matrix.transpose_mul, B.val_inv, Matrix.transpose_one]⟩
  have hfun : (fun Z : FinMat p N => Z * B.val) =
      Matrix.transpose ∘ ((fun Z => Bt.val * Z) ∘ Matrix.transpose) := by
    funext Z
    simp only [Function.comp_apply, Matrix.transpose_mul, Matrix.transpose_transpose, Bt]
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), glHaar_map_transpose,
    glHaar_map_mul_left, glHaar_map_transpose]

/-- The exact left-and-right multiplicative Haar invariance statement. -/
theorem multiplicativeHaarInvariant (N : ℕ) (B : (FinMat p N)ˣ) :
    (glHaar p N).map (fun Z => B.val * Z) = glHaar p N ∧
      (glHaar p N).map (fun Z => Z * B.val) = glHaar p N :=
  ⟨glHaar_map_mul_left p B, glHaar_map_mul_right p B⟩

end PadicHua
