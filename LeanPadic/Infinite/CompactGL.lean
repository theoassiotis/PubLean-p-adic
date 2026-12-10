module

public import LeanPadic.Infinite.NoiseHaar
public import LeanPadic.Haar.GLNormalization
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.MeasureTheory.Group.Arithmetic

/-! Actual compact multiplicative Haar probability on the integral GL.
Its matrix-value law is the normalized restriction of independent additive Haar. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The matrix-unit group is compact, including dimension zero. -/
instance integralGL_compactSpace (N : ℕ) : CompactSpace (IntegralGL p N) := by
  let : CompactSpace (Matrix (Fin N) (Fin N) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin N → Fin N → ℤ_[p]))
  infer_instance

/-- Matrix value is a closed topological embedding of the compact unit group. -/
theorem integralGL_val_isClosedEmbedding (N : ℕ) :
    Topology.IsClosedEmbedding (Units.val : IntegralGL p N → Matrix (Fin N) (Fin N) ℤ_[p]) :=
  Units.continuous_val.isClosedEmbedding Units.val_injective

/-- The existing units measurable space is exactly compatible with the compact topology. -/
theorem integralGL_val_measurableEmbedding (N : ℕ) :
    MeasurableEmbedding (Units.val : IntegralGL p N → Matrix (Fin N) (Fin N) ℤ_[p]) := by
  apply MeasurableEmbedding.iff_comap_eq.mpr
  exact ⟨Units.val_injective, rfl, (integralGL_val_isClosedEmbedding p N).isClosed_range.measurableSet⟩

instance integralGL_borelSpace (N : ℕ) : BorelSpace (IntegralGL p N) :=
  (integralGL_val_measurableEmbedding p N).borelSpace
    (integralGL_val_isClosedEmbedding p N).toIsEmbedding.toIsInducing

/-- Haar probability normalized on the whole compact group. -/
def compactGLHaar (N : ℕ) : Measure (IntegralGL p N) :=
  Measure.haarMeasure
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by simp }

instance compactGLHaar_isHaarMeasure (N : ℕ) : (compactGLHaar p N).IsHaarMeasure := by
  unfold compactGLHaar
  infer_instance

instance compactGLHaar_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (compactGLHaar p N) := by
  constructor
  exact Measure.haarMeasure_self

/-- Left multiplication preserves the actual compact Haar probability. -/
theorem compactGLHaar_map_mul_left {N : ℕ} (B : IntegralGL p N) :
    (compactGLHaar p N).map (fun C => B * C) = compactGLHaar p N :=
  map_mul_left_eq_self _ B

/-- Right multiplication also preserves the actual compact Haar probability. -/
theorem compactGLHaar_map_mul_right {N : ℕ} (B : IntegralGL p N) :
    (compactGLHaar p N).map (fun C => C * B) = compactGLHaar p N := by
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

instance compactGLHaar_isMulRightInvariant (N : ℕ) :
    (compactGLHaar p N).IsMulRightInvariant :=
  ⟨fun B => compactGLHaar_map_mul_right p B⟩

/-- Entrywise inclusion into field matrices is continuous on the actual compact group. -/
theorem continuous_integralGL_rationalMatrix (N : ℕ) :
    Continuous (rationalMatrix p : IntegralGL p N → FinMat p N) :=
  PadicInt.isOpenEmbedding_coe.matrix_map.continuous.comp Units.continuous_val

/-- Entrywise inclusion into field matrices is measurable for the existing Borel structures. -/
theorem measurable_integralGL_rationalMatrix (N : ℕ) :
    Measurable (rationalMatrix p : IntegralGL p N → FinMat p N) :=
  (continuous_integralGL_rationalMatrix p N).measurable

/-- Left multiplication as a measure-preserving transformation. -/
theorem compactGLHaar_measurePreserving_mul_left {N : ℕ} (B : IntegralGL p N) :
    MeasurePreserving (fun C => B * C) (compactGLHaar p N) (compactGLHaar p N) :=
  ⟨(continuous_const.mul continuous_id).measurable, compactGLHaar_map_mul_left p B⟩

/-- Right multiplication as a measure-preserving transformation. -/
theorem compactGLHaar_measurePreserving_mul_right {N : ℕ} (B : IntegralGL p N) :
    MeasurePreserving (fun C => C * B) (compactGLHaar p N) (compactGLHaar p N) :=
  ⟨(continuous_id.mul continuous_const).measurable, compactGLHaar_map_mul_right p B⟩

/-- The matrix-value embedding has exactly the invertible integral matrices as its range. -/
theorem integralGL_val_range (N : ℕ) :
    Set.range (Units.val : IntegralGL p N → Matrix (Fin N) (Fin N) ℤ_[p]) = {A | IsUnit A} := by
  ext A
  constructor
  · rintro ⟨B, rfl⟩
    exact B.isUnit
  · intro hA
    exact ⟨hA.unit, IsUnit.unit_spec hA⟩

/-- The actual independent-entry probability of integral matrix invertibility. -/
theorem integerMatrixHaar_isUnit (N : ℕ) :
    integerMatrixHaar p N {A | IsUnit A} = ENNReal.ofReal (qPochhammer (q p) (q p) N) := by
  calc
    _ = residueMatrixHaar p N {A | IsUnit A} := by
      rw [← integerMatrixHaar_map_toZMod p N,
        Measure.map_apply (continuous_matrix_toZMod p N).measurable ((Set.toFinite _).measurableSet)]
      congr 1
      ext A
      exact (matrix_toZMod_isUnit_iff p N A).symm
    _ = _ := (matrixHaar_integralGL_eq_residue p N).symm.trans (matrixHaar_integralGLSet p N)

/-- Ambient left multiplication by an integral matrix unit. -/
def compactGLMatrixLeftAddEquiv {N : ℕ} (B : IntegralGL p N) :
    Matrix (Fin N) (Fin N) ℤ_[p] ≃+ Matrix (Fin N) (Fin N) ℤ_[p] where
  toFun A := B.val * A
  invFun A := B.inv * A
  left_inv A := by
    change B.inv * (B.val * A) = A
    rw [← Matrix.mul_assoc, B.inv_val, one_mul]
  right_inv A := by
    change B.val * (B.inv * A) = A
    rw [← Matrix.mul_assoc, B.val_inv, one_mul]
  map_add' A C := Matrix.mul_add _ _ _

/-- Integral left multiplication preserves independent additive matrix Haar. -/
theorem integerMatrixHaar_map_mul_left {N : ℕ} (B : IntegralGL p N) :
    (integerMatrixHaar p N).map (fun A => B.val * A) = integerMatrixHaar p N := by
  let : LocallyCompactSpace (Matrix (Fin N) (Fin N) ℤ_[p]) :=
    inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → ℤ_[p]))
  let : SecondCountableTopology (Matrix (Fin N) (Fin N) ℤ_[p]) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℤ_[p]))
  exact probability_addHaar_map_addEquiv (integerMatrixHaar p N) (integerMatrixHaar p N)
    (compactGLMatrixLeftAddEquiv p B) (continuous_const.mul continuous_id)
    (continuous_const.mul continuous_id)

/-- Pull the additive matrix volume back along the actual matrix-unit embedding. -/
def compactGLAdditiveVolume (N : ℕ) : Measure (IntegralGL p N) :=
  (integerMatrixHaar p N).comap Units.val

@[simp] theorem compactGLAdditiveVolume_univ (N : ℕ) :
    compactGLAdditiveVolume p N Set.univ = ENNReal.ofReal (qPochhammer (q p) (q p) N) := by
  rw [compactGLAdditiveVolume, (integralGL_val_measurableEmbedding p N).comap_apply,
    Set.image_univ, integralGL_val_range, integerMatrixHaar_isUnit]

/-- Matrix value commutes with left multiplication, including inverse images of all events. -/
theorem integralGL_val_image_preimage_mul_left {N : ℕ} (B : IntegralGL p N)
    (S : Set (IntegralGL p N)) :
    Units.val '' ((fun C => B * C) ⁻¹' S) =
      (fun A => B.val * A) ⁻¹' (Units.val '' S) := by
  ext A
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact ⟨B * C, hC, rfl⟩
  · rintro ⟨C, hC, hCA⟩
    refine ⟨B⁻¹ * C, ?_, ?_⟩
    · change B * (B⁻¹ * C) ∈ S
      simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hC
    · change B.inv * C.val = A
      rw [hCA, ← Matrix.mul_assoc, B.inv_val, one_mul]

instance compactGLAdditiveVolume_isMulLeftInvariant (N : ℕ) :
    (compactGLAdditiveVolume p N).IsMulLeftInvariant := by
  constructor
  intro B
  ext S hS
  rw [Measure.map_apply
    (show Continuous (fun C : IntegralGL p N => B * C) from continuous_const.mul continuous_id).measurable hS]
  change (integerMatrixHaar p N).comap Units.val ((fun C => B * C) ⁻¹' S) =
    (integerMatrixHaar p N).comap Units.val S
  rw [(integralGL_val_measurableEmbedding p N).comap_apply,
    (integralGL_val_measurableEmbedding p N).comap_apply,
    integralGL_val_image_preimage_mul_left]
  have h := congrArg (fun μ : Measure (Matrix (Fin N) (Fin N) ℤ_[p]) => μ (Units.val '' S))
    (integerMatrixHaar_map_mul_left p B)
  rw [Measure.map_apply
    (show Continuous (fun A : Matrix (Fin N) (Fin N) ℤ_[p] => B.val * A) from
      continuous_const.mul continuous_id).measurable
    ((integralGL_val_measurableEmbedding p N).measurableSet_image.mpr hS)] at h
  exact h

/-- The explicitly normalized additive-volume construction on the actual compact group. -/
def compactGLNormalizedVolume (N : ℕ) : Measure (IntegralGL p N) :=
  (ENNReal.ofReal (qPochhammer (q p) (q p) N))⁻¹ • compactGLAdditiveVolume p N

instance compactGLNormalizedVolume_isProbabilityMeasure (N : ℕ) :
    IsProbabilityMeasure (compactGLNormalizedVolume p N) := by
  constructor
  rw [compactGLNormalizedVolume, Measure.smul_apply, smul_eq_mul, compactGLAdditiveVolume_univ,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (q_pochhammer_pos p N)).ne' ENNReal.ofReal_ne_top]

instance compactGLNormalizedVolume_isMulLeftInvariant (N : ℕ) :
    (compactGLNormalizedVolume p N).IsMulLeftInvariant := by
  unfold compactGLNormalizedVolume
  infer_instance

instance compactGLNormalizedVolume_isHaarMeasure (N : ℕ) :
    (compactGLNormalizedVolume p N).IsHaarMeasure := by
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior (compactGLNormalizedVolume p N)
    Set.univ isCompact_univ
  · simp
  · simp
  · simp

/-- Compact Haar probability equals the explicitly normalized additive-volume construction. -/
theorem compactGLHaar_eq_normalizedVolume (N : ℕ) :
    compactGLHaar p N = compactGLNormalizedVolume p N :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- The exact matrix-value law, with the already proved q-Pochhammer normalizer. -/
theorem compactGLHaar_map_val (N : ℕ) :
    (compactGLHaar p N).map Units.val =
      (ENNReal.ofReal (qPochhammer (q p) (q p) N))⁻¹ •
        (integerMatrixHaar p N).restrict {A | IsUnit A} := by
  rw [compactGLHaar_eq_normalizedVolume, compactGLNormalizedVolume,
    Measure.map_smul _ (integralGL_val_measurableEmbedding p N).measurable.aemeasurable,
    compactGLAdditiveVolume, (integralGL_val_measurableEmbedding p N).map_comap,
    integralGL_val_range]

end PadicHua
