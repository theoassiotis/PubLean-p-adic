module

public import LeanPadic.Singular.DoubleCoset

/-! The additive-volume/index bridge for integral matrix double cosets.
Numerical evaluation of the finite stabilizer index is separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical BigOperators NNReal ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- A right integral coset of a field matrix unit, in the full matrix space. -/
def matrixIntegralCoset {N : ℕ} (D : (FinMat p N)ˣ) : Set (FinMat p N) :=
  (fun Z => D⁻¹.val * Z) ⁻¹' integralGLSet p N

theorem measurableSet_matrixIntegralCoset {N : ℕ} (D : (FinMat p N)ˣ) :
    MeasurableSet (matrixIntegralCoset p D) :=
  (measurableSet_integralGLSet p N).preimage (by fun_prop)

theorem mem_matrixIntegralCoset_iff {N : ℕ} (D : (FinMat p N)ˣ) (Z : FinMat p N) :
    Z ∈ matrixIntegralCoset p D ↔ ∃ C : IntegralGL p N, Z = D.val * rationalMatrix p C := by
  change (∃ C : IntegralGL p N, rationalMatrix p C = D⁻¹.val * Z) ↔ _
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rw [hC, ← Matrix.mul_assoc]
    simp
  · rintro ⟨C, rfl⟩
    exact ⟨C, by simp [← Matrix.mul_assoc]⟩

/-- Multiplying the representative on the right by an integral unit leaves its coset unchanged. -/
theorem matrixIntegralCoset_mul_integral {N : ℕ} (D : (FinMat p N)ˣ)
    (B : IntegralGL p N) :
    matrixIntegralCoset p (D * rationalIntegralGLHom p N B) = matrixIntegralCoset p D := by
  ext Z
  simp only [mem_matrixIntegralCoset_iff, Units.val_mul, rationalIntegralGLHom_val]
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨B * C, by rw [rationalMatrix_mul, Matrix.mul_assoc]⟩
  · rintro ⟨C, rfl⟩
    refine ⟨B⁻¹ * C, ?_⟩
    rw [rationalMatrix_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rationalMatrix p B),
      rationalMatrix_mul_inv, Matrix.one_mul]

/-- The actual volume of one right integral coset. -/
theorem matrixHaar_matrixIntegralCoset {N : ℕ} (D : (FinMat p N)ˣ) :
    matrixHaar p N (matrixIntegralCoset p D) =
      (‖D.val.det‖₊ ^ N : ℝ≥0) * matrixHaar p N (integralGLSet p N) := by
  have h := congrArg (fun μ : Measure (FinMat p N) => μ (integralGLSet p N))
    (matrixHaar_map_mul_left p D⁻¹)
  rw [Measure.map_apply (by fun_prop) (measurableSet_integralGLSet p N),
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  change matrixHaar p N (matrixIntegralCoset p D) = _ at h
  convert h using 2
  have hd : (D⁻¹.val).det = D.val.det⁻¹ := by
    have he := congrArg Matrix.det D.val_inv
    simp only [Matrix.det_mul, Matrix.det_one] at he
    apply mul_left_cancel₀ (Matrix.isUnits_det_units D).ne_zero
    rw [mul_inv_cancel₀ (Matrix.isUnits_det_units D).ne_zero]
    exact he
  rw [hd, nnnorm_inv, inv_inv]

/-- Representatives related by the true stabilizer give the same integral coset. -/
theorem matrixIntegralCoset_eq_of_stabilizer {N : ℕ} (D : (FinMat p N)ˣ)
    (B C : IntegralGL p N)
    (h : B⁻¹ * C ∈ integralConjugationStabilizer p D) :
    matrixIntegralCoset p (rationalIntegralGLHom p N B * D) =
      matrixIntegralCoset p (rationalIntegralGLHom p N C * D) := by
  let f := rationalIntegralGLHom p N
  change (MulAut.conj D⁻¹) (f (B⁻¹ * C)) ∈ f.range at h
  obtain ⟨W, hW⟩ := MonoidHom.mem_range.mp h
  have he : f C * D = (f B * D) * f W := by
    rw [hW]
    change f C * D = (f B * D) * (D⁻¹ * f (B⁻¹ * C) * D)
    simp only [map_mul, map_inv]
    group
  change matrixIntegralCoset p (f B * D) = matrixIntegralCoset p (f C * D)
  rw [he, matrixIntegralCoset_mul_integral]

/-- Intersecting cosets force their integral representatives to differ by the stabilizer. -/
theorem stabilizer_of_matrixIntegralCoset_inter {N : ℕ} (D : (FinMat p N)ˣ)
    (B C : IntegralGL p N)
    (h : (matrixIntegralCoset p (rationalIntegralGLHom p N B * D) ∩
      matrixIntegralCoset p (rationalIntegralGLHom p N C * D)).Nonempty) :
    B⁻¹ * C ∈ integralConjugationStabilizer p D := by
  obtain ⟨Z, hB, hC⟩ := h
  obtain ⟨U, hU⟩ := (mem_matrixIntegralCoset_iff p _ Z).mp hB
  obtain ⟨V, hV⟩ := (mem_matrixIntegralCoset_iff p _ Z).mp hC
  let f := rationalIntegralGLHom p N
  have he : (f B * D) * f U = (f C * D) * f V := Units.ext (hU.symm.trans hV)
  change (MulAut.conj D⁻¹) (f (B⁻¹ * C)) ∈ f.range
  apply MonoidHom.mem_range.mpr
  refine ⟨U * V⁻¹, ?_⟩
  change f (U * V⁻¹) = D⁻¹ * f (B⁻¹ * C) * D
  simp only [map_mul, map_inv]
  calc
    f U * (f V)⁻¹ = ((f B * D)⁻¹ * ((f B * D) * f U)) * (f V)⁻¹ := by group
    _ = ((f B * D)⁻¹ * ((f C * D) * f V)) * (f V)⁻¹ := by rw [he]
    _ = D⁻¹ * ((f B)⁻¹ * f C) * D := by group

/-- One measurable orbit piece for each left coset of the integral stabilizer. -/
def singularOrbitCoset {N : ℕ} (k : IntegerSpectrum N)
    (q : IntegralGL p N ⧸ integralConjugationStabilizer p (singularDiagonalUnit p k)) :
    Set (FinMat p N) :=
  matrixIntegralCoset p (rationalIntegralGLHom p N q.out * singularDiagonalUnit p k)

theorem measurableSet_singularOrbitCoset {N : ℕ} (k : IntegerSpectrum N)
    (q : IntegralGL p N ⧸ integralConjugationStabilizer p (singularDiagonalUnit p k)) :
    MeasurableSet (singularOrbitCoset p k q) := measurableSet_matrixIntegralCoset p _

/-- Distinct quotient representatives give disjoint matrix pieces. -/
theorem pairwiseDisjoint_singularOrbitCoset {N : ℕ} (k : IntegerSpectrum N) :
    Pairwise (fun q r => Disjoint (singularOrbitCoset p k q) (singularOrbitCoset p k r)) := by
  intro q r hqr
  apply Set.disjoint_left.mpr
  intro Z hq hr
  have hrel := stabilizer_of_matrixIntegralCoset_inter p (singularDiagonalUnit p k)
    q.out r.out ⟨Z, hq, hr⟩
  have he := QuotientGroup.eq.mpr hrel
  have h : q = r := by
    simpa only [QuotientGroup.out_eq'] using he
  exact hqr h

/-- The actual full-rank stratum is the disjoint union indexed by the genuine stabilizer quotient. -/
theorem singularStratum_eq_iUnion_orbitCoset {N : ℕ} (k : IntegerSpectrum N) :
    {Z : FinMat p N | singularWitness p Z (integerSpectrumParameter k)} =
      ⋃ q, singularOrbitCoset p k q := by
  ext Z
  constructor
  · rintro ⟨B, C, hZ⟩
    let H := integralConjugationStabilizer p (singularDiagonalUnit p k)
    let q : IntegralGL p N ⧸ H := QuotientGroup.mk B
    apply Set.mem_iUnion.mpr
    refine ⟨q, ?_⟩
    have hrel : q.out⁻¹ * B ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    change Z ∈ matrixIntegralCoset p
      (rationalIntegralGLHom p N q.out * singularDiagonalUnit p k)
    rw [matrixIntegralCoset_eq_of_stabilizer p (singularDiagonalUnit p k) q.out B hrel]
    apply (mem_matrixIntegralCoset_iff p _ Z).mpr
    exact ⟨C, hZ⟩
  · intro hZ
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hZ
    obtain ⟨C, hC⟩ := (mem_matrixIntegralCoset_iff p _ Z).mp hq
    exact ⟨q.out, C, hC⟩

/-- Every orbit piece has determinant-scaled integral GL volume. -/
theorem matrixHaar_singularOrbitCoset {N : ℕ} (k : IntegerSpectrum N)
    (q : IntegralGL p N ⧸ integralConjugationStabilizer p (singularDiagonalUnit p k)) :
    matrixHaar p N (singularOrbitCoset p k q) =
      (‖(singularDiagonalUnit p k).val.det‖₊ ^ N : ℝ≥0) *
        matrixHaar p N (integralGLSet p N) := by
  unfold singularOrbitCoset
  rw [matrixHaar_matrixIntegralCoset]
  have hn : ‖(rationalIntegralGLHom p N q.out * singularDiagonalUnit p k).val.det‖₊ =
      ‖(singularDiagonalUnit p k).val.det‖₊ := by
    apply NNReal.coe_injective
    change ‖(rationalMatrix p q.out * (singularDiagonalUnit p k).val).det‖ = _
    rw [Matrix.det_mul, norm_mul, norm_det_rationalMatrix, one_mul]
    rfl
  rw [hn]

/-- The actual additive volume of a full-rank stratum equals the stabilizer
index times the volume of one integral coset. No numerical index formula is assumed. -/
theorem matrixHaar_singularStratum_eq_index {N : ℕ} (k : IntegerSpectrum N) :
    matrixHaar p N {Z | singularWitness p Z (integerSpectrumParameter k)} =
      (integralConjugationStabilizer p (singularDiagonalUnit p k)).index *
        ((‖(singularDiagonalUnit p k).val.det‖₊ ^ N : ℝ≥0) *
          matrixHaar p N (integralGLSet p N)) := by
  let H := integralConjugationStabilizer p (singularDiagonalUnit p k)
  let : H.FiniteIndex := diagonalConjugationStabilizer_finiteIndex p k
  let : Fintype (IntegralGL p N ⧸ H) := Fintype.ofFinite _
  rw [singularStratum_eq_iUnion_orbitCoset,
    measure_iUnion (pairwiseDisjoint_singularOrbitCoset p k)
      (measurableSet_singularOrbitCoset p k)]
  simp only [matrixHaar_singularOrbitCoset]
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  rfl

end PadicHua
