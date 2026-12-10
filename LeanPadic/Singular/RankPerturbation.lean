module

public import LeanPadic.Singular.Numbers
public import LeanPadic.Singular.Counts
public import LeanPadic.Haar.Residue
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank lower bounds from singular directions surviving bounded additive noise.
The determinant input is proved by reduction modulo the maximal ideal. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- A matrix which is entrywise strictly smaller than one cannot make the
identity singular. This includes the zero-dimensional determinant. -/
theorem det_one_add_small_ne_zero {r : ℕ} (M : FinMat p r)
    (hM : ∀ i j, ‖M i j‖ < 1) : (1 + M).det ≠ 0 := by
  let E : Matrix (Fin r) (Fin r) ℤ_[p] := fun i j => ⟨M i j, (hM i j).le⟩
  have hred : PadicInt.toZMod.mapMatrix E = 0 := by
    ext i j
    change PadicInt.toZMod (E i j) = 0
    have h := (toZMod_eq_iff_norm_sub_lt_one p (E i j) 0).mpr (by
      rw [sub_zero, PadicInt.norm_def]
      exact hM i j)
    simpa using h
  have hdet : (1 + E).det ≠ 0 := by
    intro hz
    have h := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hz
    rw [RingHom.map_det, map_add, map_one, hred, add_zero, Matrix.det_one, map_zero] at h
    exact one_ne_zero h
  have hfield : PadicInt.Coe.ringHom.mapMatrix (1 + E) = 1 + M := by
    rw [map_add, map_one]
    rfl
  rw [← hfield, ← RingHom.map_det]
  exact fun h => hdet (Subtype.coe_injective (by simpa using h))

/-- Strictly nonintegral diagonal entries dominate every integral perturbation. -/
theorem det_diagonal_add_integral_ne_zero {r : ℕ} (d : Fin r → ℚ_[p])
    (hd : ∀ i, 1 < ‖d i‖) (W : FinMat p r) (hW : ∀ i j, ‖W i j‖ ≤ 1) :
    (Matrix.diagonal d + W).det ≠ 0 := by
  have hd0 (i : Fin r) : d i ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hd i))
  let M : FinMat p r := Matrix.diagonal (fun i => (d i)⁻¹) * W
  have hM : ∀ i j, ‖M i j‖ < 1 := by
    intro i j
    simp only [M, Matrix.diagonal_mul, norm_mul, norm_inv]
    calc
      ‖d i‖⁻¹ * ‖W i j‖ ≤ ‖d i‖⁻¹ * 1 := mul_le_mul_of_nonneg_left (hW i j) (by positivity)
      _ < 1 := by simpa using (inv_lt_one₀ (zero_lt_one.trans (hd i))).mpr (hd i)
  have heq : Matrix.diagonal d + W = Matrix.diagonal d * (1 + M) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    dsimp only [M]
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i => d i * (d i)⁻¹) = (1 : FinMat p r) := by
      ext i j
      change (if i = j then d i * (d i)⁻¹ else 0) = (if i = j then 1 else 0)
      split <;> simp [hd0]
    rw [hdiag, Matrix.one_mul]
  rw [heq, Matrix.det_mul]
  exact mul_ne_zero (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd0 i))
    (det_one_add_small_ne_zero p M hM)

/-- A diagonal direction is nonintegral after scaling exactly above the
corresponding integer threshold. -/
theorem one_lt_norm_scaled_diagEntry_iff (m : ℤ) (k : Exponent) :
    1 < ‖(p : ℚ_[p]) ^ m * diagEntry p k‖ ↔ (m : Exponent) < k := by
  cases k using WithBot.recBotCoe with
  | bot => simp
  | coe z =>
    have hp : (p : ℝ) ≠ 0 := (zero_lt_one.trans (prime_real_one_lt p)).ne'
    simp only [norm_mul, Padic.norm_p_zpow, norm_diagEntry_coe, ← zpow_add₀ hp,
      one_lt_zpow_iff_right₀ (prime_real_one_lt p), WithBot.coe_lt_coe]
    omega

/-- Every nonintegral diagonal direction survives subtraction of an integral
matrix and hence forces an independent direction in the remaining matrix. -/
theorem nonintegral_diagonal_count_le_rank {N : ℕ} (d : Fin N → ℚ_[p])
    (R W : FinMat p N) (h : Matrix.diagonal d = R + W) (hW : ∀ i j, ‖W i j‖ ≤ 1) :
    (Finset.univ.filter (fun i => 1 < ‖d i‖)).card ≤ R.rank := by
  let s := Finset.univ.filter (fun i => 1 < ‖d i‖)
  let f : Fin s.card → Fin N := s.orderEmbOfFin rfl
  have hf : Function.Injective f := (s.orderEmbOfFin rfl).injective
  have hfd (i : Fin s.card) : 1 < ‖d (f i)‖ := by
    have hi : f i ∈ s := by
      rw [← s.image_orderEmbOfFin_univ rfl]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (Finset.mem_filter.mp hi).2
  have hR : R.submatrix f f = Matrix.diagonal (fun i => d (f i)) +
      (-W).submatrix f f := by
    have hR : R = Matrix.diagonal d - W := (eq_sub_iff_add_eq).mpr h.symm
    calc
      _ = (Matrix.diagonal d).submatrix f f - W.submatrix f f := by rw [hR]; rfl
      _ = _ := by
        rw [Matrix.submatrix_diagonal d f hf]
        ext i j
        simp [sub_eq_add_neg, Function.comp_def]
  have hdet : (R.submatrix f f).det ≠ 0 := by
    rw [hR]
    apply det_diagonal_add_integral_ne_zero p _ hfd
    intro i j
    simpa using hW (f i) (f j)
  calc
    s.card = (R.submatrix f f).rank := by
      simpa only [Fintype.card_fin] using (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ R.rank := Matrix.rank_submatrix_le R f f

/-- Rank bounds for an actual singular decomposition after bounded noise. -/
theorem spectrumTailCount_le_rank_of_singularWitness {N : ℕ} (Z R W : FinMat p N)
    (hZ : Z = R + W) (k : DeltaN N) (hk : singularWitness p Z k) (m : ℤ)
    (hW : ∀ i j, ‖(p : ℚ_[p]) ^ m * W i j‖ ≤ 1) :
    spectrumTailCount k m ≤ R.rank := by
  obtain ⟨B, C, hBC⟩ := hk
  let c : ℚ_[p] := (p : ℚ_[p]) ^ m
  let d : Fin N → ℚ_[p] := fun i => diagEntry p (k.val i)
  let Q : FinMat p N := finiteAction p B⁻¹ C (c • R)
  let T : FinMat p N := finiteAction p B⁻¹ C (c • W)
  have hinv : finiteAction p B⁻¹ C Z = Matrix.diagonal d := by
    rw [hBC]
    change rationalMatrix p B⁻¹ *
      (rationalMatrix p B * Matrix.diagonal d * rationalMatrix p C) * rationalMatrix p C⁻¹ = _
    calc
      _ = (rationalMatrix p B⁻¹ * rationalMatrix p B) * Matrix.diagonal d *
          (rationalMatrix p C * rationalMatrix p C⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp
  have hdiag : Matrix.diagonal (fun i => c * d i) = Q + T := by
    have hscaled : finiteAction p B⁻¹ C (c • Z) = c • Matrix.diagonal d := by
      simp only [finiteAction, Matrix.mul_smul, Matrix.smul_mul] at hinv ⊢
      rw [hinv]
    rw [hZ] at hscaled
    simp only [smul_add, finiteAction, Matrix.mul_add, Matrix.add_mul] at hscaled
    dsimp only [Q, T, finiteAction]
    rw [hscaled]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hT : ∀ i j, ‖T i j‖ ≤ 1 :=
    finiteAction_norm_le_one p B⁻¹ C (c • W) hW
  have hcount := nonintegral_diagonal_count_le_rank p (fun i => c * d i) Q T hdiag hT
  have hcard : (Finset.univ.filter (fun i => 1 < ‖c * d i‖)).card = spectrumTailCount k m := by
    unfold spectrumTailCount
    congr 1
    apply Finset.filter_congr
    intro i hi
    exact one_lt_norm_scaled_diagEntry_iff p m (k.val i)
  rw [hcard] at hcount
  have hrank : Q.rank ≤ R.rank := by
    have hc : c ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have hscale : (c • R).rank = R.rank :=
      Matrix.rank_smul_of_mem_nonZeroDivisors R (mem_nonZeroDivisors_of_ne_zero hc)
    calc
      Q.rank ≤ (c • R).rank :=
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      _ = _ := hscale
  exact hcount.trans hrank

/-- The actual singular-number map satisfies the bounded-noise rank bound. -/
theorem spectrumTailCount_le_rank_of_add {N : ℕ} (Z R W : FinMat p N)
    (hZ : Z = R + W) (m : ℤ) (hW : ∀ i j, ‖(p : ℚ_[p]) ^ m * W i j‖ ≤ 1) :
    spectrumTailCount (singularNumbers p N Z) m ≤ R.rank :=
  spectrumTailCount_le_rank_of_singularWitness p Z R W hZ _ (singularNumbers_spec p N Z) m hW

end PadicHua
