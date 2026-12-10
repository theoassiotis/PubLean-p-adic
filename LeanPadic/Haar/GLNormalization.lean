module

public import LeanPadic.Haar.Residue
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import LeanPadic.QSeries

/-! Finite integral GL volume and the normalization of multiplicative Haar. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Independent compact additive Haar entries on integral matrices. -/
def integerMatrixHaar (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℤ_[p]) :=
  Measure.pi (fun _ => Measure.pi (fun _ => integerHaar p))

/-- Independent uniform residue-field entries. -/
def residueMatrixHaar (N : ℕ) : Measure (Matrix (Fin N) (Fin N) (ZMod p)) :=
  Measure.pi (fun _ => Measure.pi (fun _ => residueHaar p))

instance integerMatrixHaar_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (integerMatrixHaar p N) := by
  have h : @IsProbabilityMeasure (Fin N → Fin N → ℤ_[p]) _
      (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => integerHaar p))) := by infer_instance
  exact h

instance residueMatrixHaar_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (residueMatrixHaar p N) := by
  have h : @IsProbabilityMeasure (Fin N → Fin N → ZMod p) _
      (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => residueHaar p))) := by infer_instance
  exact h

instance integerMatrixHaar_isAddHaarMeasure (N : ℕ) : Measure.IsAddHaarMeasure (integerMatrixHaar p N) := by
  have : Measure.IsAddHaarMeasure (integerHaar p) := by unfold integerHaar; infer_instance
  have : Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin N => integerHaar p)) := by infer_instance
  have : SigmaFinite (Measure.pi (fun _ : Fin N => integerHaar p)) := by infer_instance
  have h : @Measure.IsAddHaarMeasure (Fin N → Fin N → ℤ_[p]) _ _ _
      (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => integerHaar p))) := by infer_instance
  exact h

instance residueMatrixHaar_isAddHaarMeasure (N : ℕ) : Measure.IsAddHaarMeasure (residueMatrixHaar p N) := by
  have : Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin N => residueHaar p)) := by infer_instance
  have : SigmaFinite (Measure.pi (fun _ : Fin N => residueHaar p)) := by infer_instance
  have h : @Measure.IsAddHaarMeasure (Fin N → Fin N → ZMod p) _ _ _
      (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => residueHaar p))) := by infer_instance
  exact h

/-- Entrywise reduction is continuous. -/
theorem continuous_matrix_toZMod (N : ℕ) :
    Continuous (PadicInt.toZMod.mapMatrix : Matrix (Fin N) (Fin N) ℤ_[p] → Matrix (Fin N) (Fin N) (ZMod p)) := by
  exact continuous_matrix (fun i j => (continuous_toZMod p).comp
    ((continuous_apply j).comp (continuous_apply i)))

/-- Entrywise reduction is surjective, in every dimension. -/
theorem matrix_toZMod_surjective (N : ℕ) :
    Function.Surjective (PadicInt.toZMod.mapMatrix : Matrix (Fin N) (Fin N) ℤ_[p] → Matrix (Fin N) (Fin N) (ZMod p)) := by
  intro A
  choose B hB using fun i j => ZMod.ringHom_surjective PadicInt.toZMod (A i j)
  refine ⟨B, ?_⟩
  apply Matrix.ext
  intro i j
  exact hB i j

/-- Independent integer Haar entries reduce to independent uniform residues. -/
theorem integerMatrixHaar_map_toZMod (N : ℕ) :
    (integerMatrixHaar p N).map PadicInt.toZMod.mapMatrix = residueMatrixHaar p N := by
  have : CompactSpace (Matrix (Fin N) (Fin N) (ZMod p)) :=
    inferInstanceAs (CompactSpace (Fin N → Fin N → ZMod p))
  exact (AddMonoidHom.measurePreserving (f := PadicInt.toZMod.mapMatrix.toAddMonoidHom)
    (μ := integerMatrixHaar p N) (ν := residueMatrixHaar p N)
    (continuous_matrix_toZMod p N) (matrix_toZMod_surjective p N) (by simp)).map_eq

/-- The range of entrywise inclusion consists precisely of integral matrices. -/
theorem range_integerMatrix_coe (N : ℕ) :
    Set.range (PadicInt.Coe.ringHom.mapMatrix : Matrix (Fin N) (Fin N) ℤ_[p] → FinMat p N) =
      {Z | ∀ i j, ‖Z i j‖ ≤ 1} := by
  ext Z
  constructor
  · rintro ⟨A, rfl⟩
    exact fun i j => (A i j).property
  · intro hZ
    exact ⟨fun i j => ⟨Z i j, hZ i j⟩, rfl⟩

/-- Pulling field matrix Haar back to integral matrices gives compact Haar probability. -/
theorem matrixHaar_comap_eq_integerMatrixHaar (N : ℕ) :
    (matrixHaar p N).comap PadicInt.Coe.ringHom.mapMatrix = integerMatrixHaar p N := by
  let f : Matrix (Fin N) (Fin N) ℤ_[p] →+ FinMat p N := PadicInt.Coe.ringHom.mapMatrix.toAddMonoidHom
  have hf : Topology.IsOpenEmbedding f := PadicInt.isOpenEmbedding_coe.matrix_map
  have : Measure.IsAddHaarMeasure ((matrixHaar p N).comap f) :=
    Measure.IsAddHaarMeasure.comap (mH := inferInstance) (matrixHaar p N) hf
  have : IsProbabilityMeasure ((matrixHaar p N).comap f) := by
    constructor
    rw [hf.measurableEmbedding.comap_apply, Set.image_univ]
    change matrixHaar p N (Set.range PadicInt.Coe.ringHom.mapMatrix) = 1
    rw [range_integerMatrix_coe, additiveHaarNormalization]
  have : LocallyCompactSpace (Matrix (Fin N) (Fin N) ℤ_[p]) :=
    inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → ℤ_[p]))
  change (matrixHaar p N).comap f = integerMatrixHaar p N
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Integer matrix Haar embeds as field Haar restricted to the integral unit ball. -/
theorem integerMatrixHaar_map_coe (N : ℕ) :
    (integerMatrixHaar p N).map PadicInt.Coe.ringHom.mapMatrix =
      (matrixHaar p N).restrict {Z | ∀ i j, ‖Z i j‖ ≤ 1} := by
  rw [← matrixHaar_comap_eq_integerMatrixHaar p N]
  have hf : Topology.IsOpenEmbedding
      (PadicInt.Coe.ringHom.mapMatrix : Matrix (Fin N) (Fin N) ℤ_[p] → FinMat p N) :=
    PadicInt.isOpenEmbedding_coe.matrix_map
  have h := hf.measurableEmbedding.map_comap (matrixHaar p N)
  exact h.trans (congrArg ((matrixHaar p N).restrict) (range_integerMatrix_coe p N))

/-- Each residue matrix has probability p to the negative number of entries. -/
theorem residueMatrixHaar_singleton (N : ℕ) (A : Matrix (Fin N) (Fin N) (ZMod p)) :
    residueMatrixHaar p N {A} = ((p : ℝ≥0∞)⁻¹) ^ (N * N) := by
  have h : (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => residueHaar p))) {((fun i j => A i j) : Fin N → Fin N → ZMod p)} =
      ((p : ℝ≥0∞)⁻¹) ^ (N * N) := by
    simp only [Measure.pi_singleton, residueHaar_singleton, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
  exact h

/-- Units are equivalent to the subtype of invertible elements. -/
def unitsEquivIsUnit (M : Type*) [Monoid M] : Mˣ ≃ {x : M // IsUnit x} where
  toFun u := ⟨u.val, u.isUnit⟩
  invFun x := x.property.unit
  left_inv u := Units.ext (IsUnit.unit_spec u.isUnit)
  right_inv x := Subtype.ext (IsUnit.unit_spec x.property)

/-- Probability of invertibility in the residue matrix ensemble. -/
theorem residueMatrixHaar_isUnit (N : ℕ) :
    residueMatrixHaar p N {A | IsUnit A} =
      (Nat.card (Matrix (Fin N) (Fin N) (ZMod p))ˣ : ℝ≥0∞) * ((p : ℝ≥0∞)⁻¹) ^ (N * N) := by
  let S : Finset (Matrix (Fin N) (Fin N) (ZMod p)) := Finset.univ.filter IsUnit
  have hset : (S : Set (Matrix (Fin N) (Fin N) (ZMod p))) = {A | IsUnit A} := by ext A; simp [S]
  have hcard : S.card = Nat.card (Matrix (Fin N) (Fin N) (ZMod p))ˣ := by
    rw [Nat.card_congr (unitsEquivIsUnit _), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hset, ← sum_measure_singleton]
  simp only [residueMatrixHaar_singleton, Finset.sum_const, nsmul_eq_mul, hcard]

/-- A scalar is an integral unit iff its residue is nonzero. -/
theorem toZMod_ne_zero_iff_isUnit (x : ℤ_[p]) :
    PadicInt.toZMod x ≠ 0 ↔ IsUnit x := by
  have h : PadicInt.toZMod x = 0 ↔ ¬IsUnit x := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff]
  exact (not_congr h).trans not_not

/-- A matrix over the integers is invertible iff its residue matrix is. -/
theorem matrix_toZMod_isUnit_iff (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ_[p]) :
    IsUnit (PadicInt.toZMod.mapMatrix A) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    ← RingHom.map_det]
  exact toZMod_ne_zero_iff_isUnit p A.det

/-- The preimage of the embedded integral general linear group. -/
theorem preimage_integralGLSet_coe (N : ℕ) :
    (PadicInt.Coe.ringHom.mapMatrix : Matrix (Fin N) (Fin N) ℤ_[p] → FinMat p N) ⁻¹' integralGLSet p N =
      {A | IsUnit A} := by
  ext A
  constructor
  · rintro ⟨B, hB⟩
    have h : B.val = A := by
      apply Matrix.ext
      intro i j
      exact PadicInt.ext (congrArg (fun Z : FinMat p N => Z i j) hB)
    rw [← h]
    exact B.isUnit
  · intro hA
    refine ⟨hA.unit, ?_⟩
    have h : hA.unit.val = A := IsUnit.unit_spec hA
    exact congrArg PadicInt.Coe.ringHom.mapMatrix h

/-- The embedded integral general linear group lies in the integral unit ball. -/
theorem integralGLSet_subset_unitBall (N : ℕ) :
    integralGLSet p N ⊆ {Z | ∀ i j, ‖Z i j‖ ≤ 1} := by
  rintro Z ⟨B, rfl⟩
  exact fun i j => (B.val i j).property

/-- The embedded integral general linear group is characterized by integral
entries and unit determinant norm. -/
theorem mem_integralGLSet_iff (N : ℕ) (Z : FinMat p N) :
    Z ∈ integralGLSet p N ↔ (∀ i j, ‖Z i j‖ ≤ 1) ∧ ‖Z.det‖ = 1 := by
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨fun i j => (B.val i j).property, ?_⟩
    have h : (B.val.det : ℚ_[p]) = (rationalMatrix p B).det := PadicInt.Coe.ringHom.map_det B.val
    rw [← h, PadicInt.norm_coe]
    exact PadicInt.isUnit_iff.mp (Matrix.isUnits_det_units B)
  · intro hZ
    let A : Matrix (Fin N) (Fin N) ℤ_[p] := fun i j => ⟨Z i j, hZ.1 i j⟩
    have hdet : (A.det : ℚ_[p]) = Z.det := PadicInt.Coe.ringHom.map_det A
    have hA : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, PadicInt.isUnit_iff, ← PadicInt.norm_coe, hdet]
      exact hZ.2
    refine ⟨hA.unit, ?_⟩
    have h : hA.unit.val = A := IsUnit.unit_spec hA
    change PadicInt.Coe.ringHom.mapMatrix hA.unit.val = Z
    rw [h]
    rfl

/-- The integral general linear group is a measurable subset of the field matrices. -/
theorem measurableSet_integralGLSet (N : ℕ) : MeasurableSet (integralGLSet p N) := by
  have hset : integralGLSet p N =
      {Z : FinMat p N | (∀ i j, ‖Z i j‖ ≤ 1) ∧ ‖Z.det‖ = 1} := by
    ext Z
    exact mem_integralGLSet_iff p N Z
  rw [hset]
  measurability

/-- The additive volume of integral GL is its finite-field invertibility probability. -/
theorem matrixHaar_integralGL_eq_residue (N : ℕ) :
    matrixHaar p N (integralGLSet p N) = residueMatrixHaar p N {A | IsUnit A} := by
  have hcoe := congrArg (fun μ : Measure (FinMat p N) => μ (integralGLSet p N))
    (integerMatrixHaar_map_coe p N)
  have hf : Continuous (PadicInt.Coe.ringHom.mapMatrix :
      Matrix (Fin N) (Fin N) ℤ_[p] → FinMat p N) :=
    PadicInt.isOpenEmbedding_coe.matrix_map.continuous
  rw [Measure.map_apply hf.measurable (measurableSet_integralGLSet p N),
    Measure.restrict_apply (measurableSet_integralGLSet p N),
    Set.inter_eq_left.mpr (integralGLSet_subset_unitBall p N), preimage_integralGLSet_coe] at hcoe
  rw [← hcoe, ← integerMatrixHaar_map_toZMod p N]
  have hm : MeasurableSet {A : Matrix (Fin N) (Fin N) (ZMod p) | IsUnit A} := (Set.toFinite _).measurableSet
  rw [Measure.map_apply (continuous_matrix_toZMod p N).measurable hm]
  congr 1
  ext A
  exact (matrix_toZMod_isUnit_iff p N A).symm

/-- The classical finite-field GL cardinal, divided by the number of all
matrices, is the q-Pochhammer product in the normalization. -/
theorem normalized_card_GL_real (N : ℕ) :
    (Nat.card (Matrix (Fin N) (Fin N) (ZMod p))ˣ : ℝ) * ((p : ℝ)⁻¹) ^ (N * N) =
      qPochhammer (q p) (q p) N := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpN : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hcard : (Nat.card (Matrix (Fin N) (Fin N) (ZMod p))ˣ : ℝ) =
      ∏ i : Fin N, ((p : ℝ) ^ N - (p : ℝ) ^ i.val) := by
    rw [Matrix.card_GL_field, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [ZMod.card, Nat.cast_sub (Nat.pow_le_pow_right hpN i.isLt.le), Nat.cast_pow, Nat.cast_pow]
  rw [hcard]
  have hconst : ((p : ℝ)⁻¹) ^ (N * N) = ∏ _ : Fin N, ((p : ℝ)⁻¹) ^ N := by
    simp [← pow_mul]
  rw [hconst, ← Finset.prod_mul_distrib]
  have hfactor (i : Fin N) :
      ((p : ℝ) ^ N - (p : ℝ) ^ i.val) * ((p : ℝ)⁻¹) ^ N =
        1 - ((p : ℝ)⁻¹) ^ (N - i.val) := by
    have he : (p : ℝ) ^ N = (p : ℝ) ^ i.val * (p : ℝ) ^ (N - i.val) := by
      rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
    rw [inv_pow, inv_pow]
    field_simp
    rw [he]
    ring
  simp_rw [hfactor]
  have hrev (i : Fin N) : N - i.val = (Fin.rev i).val + 1 := by
    simp only [Fin.val_rev]
    omega
  simp_rw [hrev]
  have hperm : (∏ i : Fin N, (1 - ((p : ℝ)⁻¹) ^ ((Fin.rev i).val + 1))) =
      ∏ i : Fin N, (1 - ((p : ℝ)⁻¹) ^ (i.val + 1)) :=
    Equiv.prod_comp (Fin.revPerm (n := N)) (fun i => 1 - ((p : ℝ)⁻¹) ^ (i.val + 1))
  rw [hperm]
  unfold qPochhammer
  have hfin := Fin.prod_univ_eq_prod_range (fun j => (1 - ((p : ℝ)⁻¹) ^ (j + 1))) N
  rw [hfin]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [q, pow_succ]
  ring

/-- The additive matrix volume of GL(N,Z_p). -/
theorem matrixHaar_integralGLSet (N : ℕ) :
    matrixHaar p N (integralGLSet p N) = ENNReal.ofReal (qPochhammer (q p) (q p) N) := by
  rw [matrixHaar_integralGL_eq_residue, residueMatrixHaar_isUnit,
    ← normalized_card_GL_real p N]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (inv_nonneg.mpr (Nat.cast_nonneg p)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos),
    ENNReal.ofReal_natCast]

/-- Equation (1): the multiplicative Haar density has mass one on
GL(N,Z_p), including the empty matrix case. -/
theorem multiplicativeHaarNormalization (N : ℕ) :
    glHaar p N (integralGLSet p N) = 1 := by
  unfold glHaar
  rw [withDensity_apply _ (measurableSet_integralGLSet p N)]
  calc
    _ = ∫⁻ _Z in integralGLSet p N,
        ENNReal.ofReal ((qPochhammer (q p) (q p) N)⁻¹) ∂matrixHaar p N := by
      apply setLIntegral_congr_fun (measurableSet_integralGLSet p N)
      intro Z hZ
      have hn := ((mem_integralGLSet_iff p N Z).mp hZ).2
      have hd : Z.det ≠ 0 := by
        intro h
        rw [h, norm_zero] at hn
        exact zero_ne_one hn
      simp [hd, hn]
    _ = _ := by
      rw [setLIntegral_const, matrixHaar_integralGLSet,
        ENNReal.ofReal_inv_of_pos (q_pochhammer_pos p N), ENNReal.inv_mul_cancel]
      · exact (ENNReal.ofReal_pos.mpr (q_pochhammer_pos p N)).ne'
      · exact ENNReal.ofReal_ne_top

end PadicHua
