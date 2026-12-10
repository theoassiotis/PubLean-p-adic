module

public import LeanPadic.Haar.GLInvariance
public import LeanPadic.Singular.Strata
public import Mathlib.GroupTheory.Index

/-! Integral conjugation stabilizers for the double-coset volume problem in
Proposition 3.1. The index and its numerical volume formula remain separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Inclusion of integral invertible matrices into field invertible matrices. -/
def rationalIntegralGLHom (N : ℕ) : IntegralGL p N →* (FinMat p N)ˣ :=
  Units.map PadicInt.Coe.ringHom.mapMatrix.toMonoidHom

@[simp] theorem rationalIntegralGLHom_val {N : ℕ} (B : IntegralGL p N) :
    (rationalIntegralGLHom p N B).val = rationalMatrix p B := rfl

/-- Membership in the embedded integral group is exactly the set predicate. -/
theorem mem_rationalIntegralGLHom_range_iff {N : ℕ} (B : (FinMat p N)ˣ) :
    B ∈ (rationalIntegralGLHom p N).range ↔ B.val ∈ integralGLSet p N := by
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, congrArg Units.val hC⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, Units.ext hC⟩

/-- Integral matrices whose conjugates by `D` are again integral invertible. -/
def integralConjugationStabilizer {N : ℕ} (D : (FinMat p N)ˣ) :
    Subgroup (IntegralGL p N) :=
  (rationalIntegralGLHom p N).range.comap
    ((MulAut.conj D⁻¹).toMonoidHom.comp (rationalIntegralGLHom p N))

/-- The stabilizer subgroup has the expected literal conjugation predicate. -/
theorem mem_integralConjugationStabilizer_iff {N : ℕ} (D : (FinMat p N)ˣ)
    (B : IntegralGL p N) :
    B ∈ integralConjugationStabilizer p D ↔
      D⁻¹.val * rationalMatrix p B * D.val ∈ integralGLSet p N := by
  change ((MulAut.conj D⁻¹) (rationalIntegralGLHom p N B)) ∈
    (rationalIntegralGLHom p N).range ↔ _
  rw [mem_rationalIntegralGLHom_range_iff]
  rfl

/-- The full-rank singular diagonal, bundled with its genuine inverse. -/
def singularDiagonalUnit {N : ℕ} (k : IntegerSpectrum N) : (FinMat p N)ˣ where
  val := Matrix.diagonal (fun j => diagEntry p (k.val j : Exponent))
  inv := Matrix.diagonal (fun j => (diagEntry p (k.val j : Exponent))⁻¹)
  val_inv := by
    have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [Matrix.diagonal_mul_diagonal]
    simp [diagEntry, zpow_ne_zero _ hp]
  inv_val := by
    have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [Matrix.diagonal_mul_diagonal]
    simp [diagEntry, zpow_ne_zero _ hp]

/-- Conjugation does not change the determinant norm of an integral unit. -/
theorem norm_det_integral_conjugate {N : ℕ} (D : (FinMat p N)ˣ)
    (B : IntegralGL p N) :
    ‖(D⁻¹.val * rationalMatrix p B * D.val).det‖ = 1 := by
  rw [Matrix.det_units_conj', norm_det_rationalMatrix]

/-- The diagonal-conjugation stabilizer is given by entrywise p-adic divisibility bounds.
Its index is evaluated by `diagonalStabilizer_index_real` in `Singular.FiniteIndexCount`. -/
theorem mem_diagonalConjugationStabilizer_iff {N : ℕ} (k : IntegerSpectrum N)
    (B : IntegralGL p N) :
    B ∈ integralConjugationStabilizer p (singularDiagonalUnit p k) ↔
      ∀ i j, ‖rationalMatrix p B i j‖ ≤ (p : ℝ) ^ (k.val i - k.val j) := by
  have hp : 0 < (p : ℝ) := lt_trans zero_lt_one (prime_real_one_lt p)
  rw [mem_integralConjugationStabilizer_iff, mem_integralGLSet_iff,
    norm_det_integral_conjugate]
  simp only [eq_self, and_true]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  change ‖((Matrix.diagonal (fun t => (diagEntry p (k.val t : Exponent))⁻¹) *
    rationalMatrix p B) * Matrix.diagonal (fun t => diagEntry p (k.val t : Exponent))) i j‖ ≤ 1 ↔ _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, norm_inv,
    norm_diagEntry_coe, norm_diagEntry_coe, zpow_sub₀ hp.ne',
    le_div_iff₀ (zpow_pos hp _), mul_assoc,
    inv_mul_le_iff₀ (zpow_pos hp _), mul_one]

/-- Reduction of an integral invertible matrix modulo a prime power. -/
def integralGLReductionHom (N M : ℕ) : IntegralGL p N →*
    (Matrix (Fin N) (Fin N) (ZMod (p ^ M)))ˣ :=
  Units.map (PadicInt.toZModPow M).mapMatrix.toMonoidHom

/-- Sufficiently fine principal congruence transformations lie in the exact
conjugation stabilizer. This is the finite-precision reduction needed for its count. -/
theorem reduction_ker_le_diagonalConjugationStabilizer {N : ℕ}
    (k : IntegerSpectrum N) (M : ℕ)
    (hM : ∀ i j, k.val j - k.val i ≤ (M : ℤ)) :
    (integralGLReductionHom p N M).ker ≤
      integralConjugationStabilizer p (singularDiagonalUnit p k) := by
  intro B hB
  apply (mem_diagonalConjugationStabilizer_iff p k B).mpr
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [sub_self, zpow_zero]
    exact (B.val i i).property
  · have hval : (PadicInt.toZModPow M).mapMatrix B.val = 1 :=
      congrArg Units.val (MonoidHom.mem_ker.mp hB)
    have hr : PadicInt.toZModPow M (B.val i j) = 0 := by
      have h := congrArg (fun A : Matrix (Fin N) (Fin N) (ZMod (p ^ M)) => A i j) hval
      simpa [Matrix.one_apply, hij] using h
    have hn : ‖B.val i j‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
      apply (PadicInt.norm_le_pow_iff_mem_span_pow (B.val i j) M).mpr
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
      exact hr
    calc
      ‖rationalMatrix p B i j‖ = ‖B.val i j‖ := PadicInt.norm_coe _
      _ ≤ (p : ℝ) ^ (-(M : ℤ)) := hn
      _ ≤ (p : ℝ) ^ (k.val i - k.val j) := by
        apply (zpow_le_zpow_iff_right₀ (prime_real_one_lt p)).mpr
        have h := hM i j
        omega

/-- The width of the finite integer spectrum provides one common precision. -/
def spectrumPrecision {N : ℕ} (k : IntegerSpectrum N) : ℕ :=
  Finset.univ.sup (fun i : Fin N =>
    Finset.univ.sup (fun j : Fin N => (k.val j - k.val i).toNat))

theorem sub_le_spectrumPrecision {N : ℕ} (k : IntegerSpectrum N) (i j : Fin N) :
    k.val j - k.val i ≤ (spectrumPrecision k : ℤ) := by
  apply (Int.self_le_toNat _).trans
  apply Int.ofNat_le.mpr
  exact Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.le_sup (f := fun j : Fin N => (k.val j - k.val i).toNat) (Finset.mem_univ j))

/-- The actual conjugation stabilizer has finite index, since it contains a
principal congruence kernel with finite target. Its numerical index is not assumed. -/
theorem diagonalConjugationStabilizer_finiteIndex {N : ℕ} (k : IntegerSpectrum N) :
    (integralConjugationStabilizer p (singularDiagonalUnit p k)).FiniteIndex := by
  let M := spectrumPrecision k
  let : NeZero (p ^ M) := ⟨pow_ne_zero M (Fact.out : p.Prime).ne_zero⟩
  let f := integralGLReductionHom p N M
  have : f.ker.FiniteIndex := inferInstance
  apply Subgroup.finiteIndex_of_le (H := f.ker)
  exact reduction_ker_le_diagonalConjugationStabilizer p k M
    (sub_le_spectrumPrecision k)

/-- The stabilizer index is exactly a ratio of finite-precision group counts.
Evaluating these two cardinalities is the finite combinatorial calculation. -/
theorem diagonalConjugationStabilizer_index_eq_card_div {N : ℕ}
    (k : IntegerSpectrum N) :
    let f := integralGLReductionHom p N (spectrumPrecision k)
    let H := integralConjugationStabilizer p (singularDiagonalUnit p k)
    H.index = Nat.card f.range / Nat.card (H.map f.rangeRestrict) := by
  let M := spectrumPrecision k
  let : NeZero (p ^ M) := ⟨pow_ne_zero M (Fact.out : p.Prime).ne_zero⟩
  let f := integralGLReductionHom p N M
  let H := integralConjugationStabilizer p (singularDiagonalUnit p k)
  change H.index = Nat.card f.range / Nat.card (H.map f.rangeRestrict)
  have hker : f.rangeRestrict.ker ≤ H := by
    rw [MonoidHom.ker_rangeRestrict]
    exact reduction_ker_le_diagonalConjugationStabilizer p k M
      (sub_le_spectrumPrecision k)
  rw [← H.index_map_eq f.rangeRestrict_surjective hker, Subgroup.index_eq_card_div]

end PadicHua
