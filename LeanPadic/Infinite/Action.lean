module

public import LeanPadic.Haar.FiniteHuaInvariance
public import LeanPadic.Infinite.Uniqueness
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.BigOperators.Fin

/-! Compatibility of the infinite action with finite corners. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Extend an integral change of basis by the identity block. -/
def blockIntegralGL {N : ℕ} (K : ℕ) (B : IntegralGL p N) :
    (Matrix (Fin N ⊕ Fin K) (Fin N ⊕ Fin K) ℤ_[p])ˣ where
  val := Matrix.fromBlocks B.val 0 0 1
  inv := Matrix.fromBlocks B⁻¹.val 0 0 1
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

/-- The same extension, using the initial-segment indexing. -/
def padIntegralGL {N : ℕ} (K : ℕ) (B : IntegralGL p N) : IntegralGL p (N + K) :=
  Units.map (Matrix.reindexRingEquiv ℤ_[p] finSumFinEquiv).toMonoidHom
    (blockIntegralGL p K B)

@[simp] theorem padIntegralGL_inv {N : ℕ} (K : ℕ) (B : IntegralGL p N) :
    padIntegralGL p K B⁻¹ = (padIntegralGL p K B)⁻¹ := by
  apply Units.ext
  rfl

@[simp] theorem rationalMatrix_pad_ll {N K : ℕ} (B : IntegralGL p N)
    (i j : Fin N) :
    rationalMatrix p (padIntegralGL p K B) (i.castAdd K) (j.castAdd K) =
      rationalMatrix p B i j := by
  simp [rationalMatrix, padIntegralGL, blockIntegralGL, Matrix.reindex_apply,
    Matrix.submatrix_apply]

@[simp] theorem rationalMatrix_pad_lr {N K : ℕ} (B : IntegralGL p N)
    (i : Fin N) (j : Fin K) :
    rationalMatrix p (padIntegralGL p K B) (i.castAdd K) (j.natAdd N) = 0 := by
  simp [rationalMatrix, padIntegralGL, blockIntegralGL, Matrix.reindex_apply,
    Matrix.submatrix_apply]

@[simp] theorem rationalMatrix_pad_rl {N K : ℕ} (B : IntegralGL p N)
    (i : Fin K) (j : Fin N) :
    rationalMatrix p (padIntegralGL p K B) (i.natAdd N) (j.castAdd K) = 0 := by
  simp [rationalMatrix, padIntegralGL, blockIntegralGL, Matrix.reindex_apply,
    Matrix.submatrix_apply]

@[simp] theorem rationalMatrix_pad_rr {N K : ℕ} (B : IntegralGL p N)
    (i j : Fin K) :
    rationalMatrix p (padIntegralGL p K B) (i.natAdd N) (j.natAdd N) =
      (1 : Matrix (Fin K) (Fin K) ℚ_[p]) i j := by
  by_cases h : i = j <;> simp [rationalMatrix, padIntegralGL, blockIntegralGL,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, h]

/-- Padding a left change of basis does not change its action on infinite matrices. -/
theorem leftAction_pad {N : ℕ} (K : ℕ) (B : IntegralGL p N) (Z : InfMat p) :
    leftAction p (padIntegralGL p K B) Z = leftAction p B Z := by
  funext i j
  by_cases hi : i < N
  · have hi' : i < N + K := by omega
    simp only [leftAction, dite_eq_left hi, dite_eq_left hi', Fin.sum_univ_add]
    change (∑ b : Fin N, rationalMatrix p (padIntegralGL p K B)
      ((⟨i, hi⟩ : Fin N).castAdd K) (b.castAdd K) * Z b j) +
      (∑ b : Fin K, rationalMatrix p (padIntegralGL p K B)
        ((⟨i, hi⟩ : Fin N).castAdd K) (b.natAdd N) * Z (b.natAdd N) j) = _
    simp only [rationalMatrix_pad_ll, rationalMatrix_pad_lr, zero_mul,
      Finset.sum_const_zero, add_zero]
  · by_cases hi' : i < N + K
    · let ii : Fin K := ⟨i - N, by omega⟩
      have he : ii.natAdd N = (⟨i, hi'⟩ : Fin (N + K)) := by
        apply Fin.ext
        simp [ii]
        omega
      simp only [leftAction, dite_eq_right hi, dite_eq_left hi', Fin.sum_univ_add]
      rw [← he]
      simp only [rationalMatrix_pad_rl, rationalMatrix_pad_rr, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.one_apply]
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      congr 1
      exact congrArg Fin.val he
    · simp [leftAction, hi, hi']

/-- Padding a right change of basis does not change its infinite action. -/
theorem rightAction_pad {N : ℕ} (K : ℕ) (C : IntegralGL p N) (Z : InfMat p) :
    rightAction p (padIntegralGL p K C) Z = rightAction p C Z := by
  funext i j
  by_cases hj : j < N
  · have hj' : j < N + K := by omega
    simp only [rightAction, dite_eq_left hj, dite_eq_left hj',
      ← padIntegralGL_inv, Fin.sum_univ_add]
    change (∑ b : Fin N, Z i b * rationalMatrix p (padIntegralGL p K C⁻¹)
      (b.castAdd K) ((⟨j, hj⟩ : Fin N).castAdd K)) +
      (∑ b : Fin K, Z i (b.natAdd N) * rationalMatrix p (padIntegralGL p K C⁻¹)
        (b.natAdd N) ((⟨j, hj⟩ : Fin N).castAdd K)) = _
    simp only [rationalMatrix_pad_ll, rationalMatrix_pad_rl, mul_zero,
      Finset.sum_const_zero, add_zero]
  · by_cases hj' : j < N + K
    · let jj : Fin K := ⟨j - N, by omega⟩
      have he : jj.natAdd N = (⟨j, hj'⟩ : Fin (N + K)) := by
        apply Fin.ext
        simp [jj]
        omega
      simp only [rightAction, dite_eq_right hj, dite_eq_left hj',
        ← padIntegralGL_inv, Fin.sum_univ_add]
      rw [← he]
      simp only [rationalMatrix_pad_lr, rationalMatrix_pad_rr, mul_zero,
        Finset.sum_const_zero, zero_add, Matrix.one_apply, mul_ite,
        mul_one]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      congr 1
      exact congrArg Fin.val he
    · simp [rightAction, hj, hj']

/-- Identity extension preserves the two-sided action. -/
theorem action_pad {N : ℕ} (K : ℕ) (B C : IntegralGL p N) :
    action p (padIntegralGL p K B) (padIntegralGL p K C) = action p B C := by
  funext Z
  simp only [action, rightAction_pad, leftAction_pad]

/-- At the acting dimension, the infinite action restricts to the finite action. -/
theorem corner_action {N : ℕ} (B C : IntegralGL p N) (Z : InfMat p) :
    corner p N (action p B C Z) = finiteAction p B C (corner p N Z) := by
  simp only [finiteAction, Matrix.mul_assoc]
  ext i j
  simp only [corner, action, leftAction, rightAction, dite_eq_left i.isLt,
    dite_eq_left j.isLt, Matrix.mul_apply]

/-- Finite corners are measurable for the product Borel sigma algebra. -/
theorem measurable_corner (N : ℕ) : Measurable (corner p N) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem measurable_leftAction {N : ℕ} (B : IntegralGL p N) :
    Measurable (leftAction p B) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  by_cases hi : i < N
  · simp only [leftAction, dite_eq_left hi]
    apply Finset.measurable_sum
    intro b hb
    exact measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply _))
  · simp only [leftAction, dite_eq_right hi]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem measurable_rightAction {N : ℕ} (C : IntegralGL p N) :
    Measurable (rightAction p C) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  by_cases hj : j < N
  · simp only [rightAction, dite_eq_left hj]
    apply Finset.measurable_sum
    intro b hb
    have hz : Measurable (fun Z : InfMat p => Z i b) :=
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    exact hz.mul measurable_const
  · simp only [rightAction, dite_eq_right hj]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem measurable_action {N : ℕ} (B C : IntegralGL p N) :
    Measurable (action p B C) :=
  (measurable_leftAction p B).comp (measurable_rightAction p C)

/-- A law for a larger square corner determines every smaller square-corner law. -/
theorem corner_map_eq_of_le {M L : ℕ} (hML : M ≤ L)
    (μ ν : Measure (InfMat p))
    (h : μ.map (corner p L) = ν.map (corner p L)) :
    μ.map (corner p M) = ν.map (corner p M) := by
  let g : FinMat p L → FinMat p M := fun Z i j => Z (i.castLE hML) (j.castLE hML)
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hc : g ∘ corner p L = corner p M := rfl
  calc
    μ.map (corner p M) = (μ.map (corner p L)).map g := by
      rw [Measure.map_map hg (measurable_corner p L), hc]
    _ = (ν.map (corner p L)).map g := by rw [h]
    _ = ν.map (corner p M) := by
      rw [Measure.map_map hg (measurable_corner p L), hc]

/-- The acted corner has the finite Hua law once the corner contains the action. -/
theorem infiniteHua_map_action_corner (s : ℝ) (μ : Measure (InfMat p))
    (hμ : IsInfiniteHua p s μ) {N : ℕ} (B C : IntegralGL p N)
    (K : ℕ) (hNK : 1 ≤ N + K) :
    (μ.map (action p B C)).map (corner p (N + K)) = finiteHua p s (N + K) := by
  let B' := padIntegralGL p K B
  let C' := padIntegralGL p K C
  have ha : action p B' C' = action p B C := action_pad p K B C
  have hc : corner p (N + K) ∘ action p B' C' =
      finiteAction p B' C' ∘ corner p (N + K) := by
    funext Z
    exact corner_action p B' C' Z
  calc
    _ = μ.map (corner p (N + K) ∘ action p B' C') := by
      rw [Measure.map_map (measurable_corner p _) (measurable_action p B C), ha]
    _ = (μ.map (corner p (N + K))).map (finiteAction p B' C') := by
      rw [hc, Measure.map_map (continuous_finiteAction p B' C').measurable
        (measurable_corner p _)]
    _ = _ := by rw [hμ.2 (N + K) hNK, finiteHua_map_finiteAction]

/-- Every infinite Hua measure is invariant under the infinite action.
This assertion is conditional on its prescribed finite laws, and requires no
separate construction or choice of an infinite Hua measure. -/
theorem infiniteHua_invariant (s : ℝ) (μ : Measure (InfMat p))
    (hμ : IsInfiniteHua p s μ) : IsInvariant p μ := by
  let : IsProbabilityMeasure μ := hμ.1
  intro N B C
  symm
  apply measure_eq_of_corner_eq p μ (μ.map (action p B C))
  intro M hM
  apply corner_map_eq_of_le p (show M ≤ N + M by omega)
  exact (hμ.2 (N + M) (by omega)).trans
    (infiniteHua_map_action_corner p s μ hμ B C M (by omega)).symm

end PadicHua
