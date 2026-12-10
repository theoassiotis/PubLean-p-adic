module

public import LeanPadic.Haar.GLInvariance
public import LeanPadic.Singular.HuaStrata
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set

/-! Equal-exponent special case of the double-coset volume used in
Proposition 3.1 of arXiv:2009.04762v2. General unequal exponents are separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Pointwise
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- A full-rank singular spectrum with every exponent equal to `k`. -/
def constantIntegerSpectrum (N : ℕ) (k : ℤ) : IntegerSpectrum N :=
  ⟨fun _ => k, antitone_const⟩

/-- A scalar diagonal is the scalar multiple of the identity matrix. -/
theorem diagonal_const_eq_smul_one (N : ℕ) (a : ℚ_[p]) :
    Matrix.diagonal (fun _ : Fin N => a) = a • (1 : FinMat p N) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.smul_apply, h]

/-- Equal integer singular exponents give exactly a scalar multiple of integral GL. -/
theorem singularStratum_constant (N : ℕ) (k : ℤ) :
    {Z : FinMat p N | singularWitness p Z
      (integerSpectrumParameter (constantIntegerSpectrum N k))} =
      (p : ℚ_[p]) ^ (-k) • integralGLSet p N := by
  let a : ℚ_[p] := (p : ℚ_[p]) ^ (-k)
  have hd : Matrix.diagonal (fun j => diagEntry p
      ((integerSpectrumParameter (constantIntegerSpectrum N k)).val j)) =
        a • (1 : FinMat p N) := diagonal_const_eq_smul_one p N a
  ext Z
  constructor
  · rintro ⟨B, C, hZ⟩
    rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      ← rationalMatrix_mul] at hZ
    exact Set.mem_smul_set.mpr ⟨rationalMatrix p (B * C), ⟨B * C, rfl⟩, hZ.symm⟩
  · rintro ⟨_, ⟨B, rfl⟩, rfl⟩
    refine ⟨B, 1, ?_⟩
    rw [hd]
    simp [a]

/-- Dilation by a nonzero field scalar multiplies matrix Haar volume by its
norm to the number of matrix entries. -/
theorem matrixHaar_smul_set (N : ℕ) (a : ℚ_[p]) (ha : a ≠ 0)
    (A : Set (FinMat p N)) (hA : MeasurableSet A) :
    matrixHaar p N (a • A) = (‖a‖₊ ^ (N * N) : ℝ≥0) * matrixHaar p N A := by
  have hm := matrixHaar_map_diagonal_left p (fun _ : Fin N => a⁻¹)
    (fun _ => inv_ne_zero ha)
  have hf : (fun Z : FinMat p N => Matrix.diagonal (fun _ => a⁻¹) * Z) =
      fun Z => a⁻¹ • Z := by
    funext Z
    ext i j
    simp [Matrix.diagonal_mul, Matrix.smul_apply]
  have hc : ‖(Matrix.diagonal (fun _ : Fin N => a⁻¹)).det‖₊⁻¹ ^ N =
      ‖a‖₊ ^ (N * N) := by
    simp [Matrix.det_diagonal, nnnorm_pow, ← pow_mul]
  rw [hf, hc] at hm
  have h := congrArg (fun μ : Measure (FinMat p N) => μ A) hm
  rw [Measure.map_apply (by fun_prop) hA, Set.preimage_smul_inv₀ ha,
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  exact h

/-- The actual additive volume of an equal-exponent singular stratum. -/
theorem matrixHaar_singularStratum_constant (N : ℕ) (k : ℤ) :
    matrixHaar p N {Z | singularWitness p Z
      (integerSpectrumParameter (constantIntegerSpectrum N k))} =
      ENNReal.ofReal ((p : ℝ) ^ (k * (N : ℤ) ^ 2)) *
        ENNReal.ofReal (qPochhammer (q p) (q p) N) := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [singularStratum_constant, matrixHaar_smul_set p N _ (zpow_ne_zero _ hp)
    _ (measurableSet_integralGLSet p N), matrixHaar_integralGLSet]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp only [NNReal.coe_pow, coe_nnnorm, Padic.norm_p_zpow, neg_neg]
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- The actual Hua mass of the equal-exponent double coset: its constant
Definition 1.4 density times the computed additive volume. -/
theorem finiteHua_singularStratum_constant (s : ℝ) (N : ℕ) (k : ℤ) :
    finiteHua p s N {Z | singularWitness p Z
      (integerSpectrumParameter (constantIntegerSpectrum N k))} =
      huaDensity p s N ((p : ℚ_[p]) ^ (-k) • (1 : FinMat p N)) *
        (ENNReal.ofReal ((p : ℝ) ^ (k * (N : ℤ) ^ 2)) *
          ENNReal.ofReal (qPochhammer (q p) (q p) N)) := by
  rw [finiteHua_singularStratum, matrixHaar_singularStratum_constant]
  congr 2
  exact diagonal_const_eq_smul_one p N ((p : ℚ_[p]) ^ (-k))

private theorem sum_odd_sub_twice_dim (N : ℕ) :
    (∑ j : Fin N, (2 * (j.val : ℝ) + 1 - 2 * N)) = -(N : ℝ) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have ht (j : Fin N) : (2 * ((j.castSucc).val : ℝ) + 1 - 2 * ((N + 1 : ℕ) : ℝ)) =
        (2 * (j.val : ℝ) + 1 - 2 * N) - 2 := by
      simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [ht]
    rw [Finset.sum_sub_distrib, ih]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring

/-- The Proposition 3.1 expression simplifies to one q-Pochhammer
factor when the integer spectrum is constant. -/
theorem finiteSingularWeight_constant (s : ℝ) (N : ℕ) (hN : 1 ≤ N) (k : ℤ) :
    finiteSingularWeight p s N (constantIntegerSpectrum N k) =
      huaConstant p s N *
        (p : ℝ) ^ (-(s + 2 * N) * ((N : ℝ) * max (k : ℝ) 0) +
          (k : ℝ) * (N : ℝ) ^ 2) * qPochhammer (q p) (q p) N := by
  have hne : N ≠ 0 := by omega
  let : NeZero N := ⟨hne⟩
  have himage : Finset.univ.image (constantIntegerSpectrum N k).val = {k} := by
    simp [constantIntegerSpectrum, Finset.image_const]
  have hmult : finiteMultiplicity (constantIntegerSpectrum N k) k = N := by
    simp [finiteMultiplicity, constantIntegerSpectrum]
  unfold finiteSingularWeight
  rw [himage]
  simp only [Finset.prod_singleton]
  rw [hmult]
  simp only [constantIntegerSpectrum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_mul, sum_odd_sub_twice_dim]
  have hexp : -(s + 2 * (N : ℝ)) * ((N : ℝ) * max (k : ℝ) 0) -
      (-(N : ℝ) ^ 2) * (k : ℝ) =
      -(s + 2 * N) * ((N : ℝ) * max (k : ℝ) 0) + (k : ℝ) * (N : ℝ) ^ 2 := by ring
  rw [hexp]
  field_simp [ne_of_gt (q_pochhammer_pos p N)]

end PadicHua
