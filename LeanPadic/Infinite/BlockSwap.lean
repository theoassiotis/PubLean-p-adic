module

public import LeanPadic.Infinite.NoiseAction
public import LeanPadic.Singular.NormalForm

/-! Finite block permutations move every prescribed finite noise-coordinate set
away from itself while preserving the source random-matrix construction. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical BigOperators
namespace PadicHua

/-- Swap the first two blocks of length M and fix all later natural numbers. -/
def blockSwapNat (M i : ℕ) : ℕ :=
  if i < M then i + M else if i < 2 * M then i - M else i

theorem blockSwapNat_involutive (M : ℕ) : Function.Involutive (blockSwapNat M) := by
  intro i
  unfold blockSwapNat
  split_ifs <;> omega

theorem blockSwapNat_lt (M i : ℕ) (hi : i < 2 * M) : blockSwapNat M i < 2 * M := by
  unfold blockSwapNat
  split_ifs <;> omega

@[simp] theorem blockSwapNat_of_lt {M i : ℕ} (hi : i < M) :
    blockSwapNat M i = i + M := by simp [blockSwapNat, hi]

@[simp] theorem blockSwapNat_of_ge {M i : ℕ} (hi : 2 * M ≤ i) :
    blockSwapNat M i = i := by simp [blockSwapNat, show ¬i < M by omega, not_lt.mpr hi]

/-- The same finite block permutation, restricted to the acting finite dimension. -/
def blockSwapFin (M : ℕ) : Equiv.Perm (Fin (2 * M)) where
  toFun i := ⟨blockSwapNat M i, blockSwapNat_lt M i i.isLt⟩
  invFun i := ⟨blockSwapNat M i, blockSwapNat_lt M i i.isLt⟩
  left_inv i := Fin.ext (blockSwapNat_involutive M i)
  right_inv i := Fin.ext (blockSwapNat_involutive M i)

/-- Permute spatial noise coordinates while retaining every series-mode index. -/
def blockSwapNoiseIndex (M : ℕ) : NoiseIndex ≃ NoiseIndex where
  toFun z := if z.1 = 2 then (z.1, blockSwapNat M z.2.1, blockSwapNat M z.2.2)
    else (z.1, z.2.1, blockSwapNat M z.2.2)
  invFun z := if z.1 = 2 then (z.1, blockSwapNat M z.2.1, blockSwapNat M z.2.2)
    else (z.1, z.2.1, blockSwapNat M z.2.2)
  left_inv z := by
    rcases z with ⟨a, n, i⟩
    by_cases ha : a = 2 <;> simp [ha, blockSwapNat_involutive M n, blockSwapNat_involutive M i]
  right_inv z := by
    rcases z with ⟨a, n, i⟩
    by_cases ha : a = 2 <;> simp [ha, blockSwapNat_involutive M n, blockSwapNat_involutive M i]

@[simp] theorem blockSwapNoiseIndex_last (M : ℕ) (z : NoiseIndex) :
    (blockSwapNoiseIndex M z).2.2 = blockSwapNat M z.2.2 := by
  simp only [blockSwapNoiseIndex, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Every finite noise-coordinate set can be moved disjointly by one spatial block swap. -/
theorem exists_blockSwapNoiseIndex_disjoint (F : Finset NoiseIndex) :
    ∃ M : ℕ, Disjoint (F : Set NoiseIndex) ((blockSwapNoiseIndex M) '' (F : Set NoiseIndex)) := by
  let M := F.sup (fun z => max z.2.1 z.2.2) + 1
  have hbound (z : NoiseIndex) (hz : z ∈ F) : z.2.2 < M := by
    have h := Finset.le_sup (f := fun z : NoiseIndex => max z.2.1 z.2.2) hz
    dsimp [M]
    omega
  refine ⟨M, Set.disjoint_left.mpr ?_⟩
  intro z hz hz'
  obtain ⟨w, hw, rfl⟩ := hz'
  have hzlast := hbound _ hz
  rw [blockSwapNoiseIndex_last, blockSwapNat_of_lt (hbound w hw)] at hzlast
  omega

variable (p : ℕ) [Fact p.Prime]

/-- Precomposition by the finite spatial noise permutation. -/
def blockSwapNoise (M : ℕ) : Noise p ≃+ Noise p where
  toFun ω z := ω (blockSwapNoiseIndex M z)
  invFun ω z := ω ((blockSwapNoiseIndex M).symm z)
  left_inv ω := by funext z; exact congrArg ω ((blockSwapNoiseIndex M).apply_symm_apply z)
  right_inv ω := by funext z; exact congrArg ω ((blockSwapNoiseIndex M).symm_apply_apply z)
  map_add' _ _ := rfl

theorem continuous_blockSwapNoise (M : ℕ) : Continuous (blockSwapNoise p M) :=
  continuous_pi (fun _ => continuous_apply _)

theorem continuous_blockSwapNoise_symm (M : ℕ) : Continuous (blockSwapNoise p M).symm :=
  continuous_pi (fun _ => continuous_apply _)

theorem noiseLaw_measurePreserving_blockSwapNoise (M : ℕ) :
    MeasurePreserving (blockSwapNoise p M) (noiseLaw p) (noiseLaw p) :=
  noiseLaw_measurePreserving_addEquiv p (blockSwapNoise p M) (continuous_blockSwapNoise p M)
    (continuous_blockSwapNoise_symm p M)

/-- The rank-one series and residual matrix both undergo the same spatial permutation. -/
theorem randomEntry_blockSwapNoise (M : ℕ) (k : Delta) (ω : Noise p) :
    randomEntry p k (blockSwapNoise p M ω) =
      fun i j => randomEntry p k ω (blockSwapNat M i) (blockSwapNat M j) := by
  funext i j
  rfl

/-- The finite integral matrix unit implementing the block swap. -/
def blockSwapIntegralGL (M : ℕ) : IntegralGL p (2 * M) :=
  permutationIntegralGL p (blockSwapFin M)

@[simp] theorem blockSwapIntegralGL_inv (M : ℕ) :
    (blockSwapIntegralGL p M)⁻¹ = blockSwapIntegralGL p M := by
  apply Units.ext
  rfl

/-- The block permutation acts on infinite rows by the extended natural-number swap. -/
theorem leftAction_blockSwapIntegralGL (M : ℕ) (Z : InfMat p) :
    leftAction p (blockSwapIntegralGL p M) Z =
      fun i j => Z (blockSwapNat M i) j := by
  funext i j
  by_cases hi : i < 2 * M
  · simp only [leftAction, dite_eq_left hi, blockSwapIntegralGL,
      rationalMatrix_permutationIntegralGL, Matrix.submatrix_apply, Matrix.one_apply,
      id_eq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    rfl
  · simp only [leftAction, dite_eq_right hi, blockSwapNat_of_ge (le_of_not_gt hi)]

/-- The same block permutation acts on columns; it is its own inverse. -/
theorem rightAction_blockSwapIntegralGL (M : ℕ) (Z : InfMat p) :
    rightAction p (blockSwapIntegralGL p M) Z =
      fun i j => Z i (blockSwapNat M j) := by
  funext i j
  by_cases hj : j < 2 * M
  · simp only [rightAction, dite_eq_left hj]
    rw [blockSwapIntegralGL_inv]
    simp only [blockSwapIntegralGL, rationalMatrix_permutationIntegralGL, Matrix.submatrix_apply,
      Matrix.one_apply, id_eq]
    have heq (b : Fin (2 * M)) : blockSwapFin M b = ⟨j, hj⟩ ↔
        b = blockSwapFin M ⟨j, hj⟩ := by
      exact (Equiv.eq_symm_apply (blockSwapFin M)).symm
    simp_rw [heq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rfl
  · simp only [rightAction, dite_eq_right hj, blockSwapNat_of_ge (le_of_not_gt hj)]

/-- The spatial block swap is exactly one of the finite two-sided actions. -/
theorem action_blockSwapIntegralGL (M : ℕ) (Z : InfMat p) :
    action p (blockSwapIntegralGL p M) (blockSwapIntegralGL p M) Z =
      fun i j => Z (blockSwapNat M i) (blockSwapNat M j) := by
  rw [action, rightAction_blockSwapIntegralGL, leftAction_blockSwapIntegralGL]

/-- The actual random-matrix construction intertwines the noise permutation and
an finite integral two-sided matrix action. -/
theorem randomEntry_blockSwapNoise_action (M : ℕ) (k : Delta) (ω : Noise p) :
    randomEntry p k (blockSwapNoise p M ω) =
      action p (blockSwapIntegralGL p M) (blockSwapIntegralGL p M) (randomEntry p k ω) := by
  rw [randomEntry_blockSwapNoise, action_blockSwapIntegralGL]

/-- An invariant matrix event pulls back to an event invariant under every spatial block swap. -/
theorem randomEntry_preimage_blockSwapNoise (M : ℕ) (k : Delta)
    (A : Set (InfMat p))
    (hA : ∀ (N : ℕ) (B C : IntegralGL p N), (action p B C) ⁻¹' A = A) :
    (blockSwapNoise p M) ⁻¹' ((randomEntry p k) ⁻¹' A) = (randomEntry p k) ⁻¹' A := by
  rw [← Set.preimage_comp]
  have hcomp : randomEntry p k ∘ blockSwapNoise p M =
      action p (blockSwapIntegralGL p M) (blockSwapIntegralGL p M) ∘ randomEntry p k := by
    funext ω
    exact randomEntry_blockSwapNoise_action p M k ω
  rw [hcomp, Set.preimage_comp, hA]

/-- Every finite coordinate set admits a disjoint, law-preserving permutation
that preserves the pullback of an invariant matrix event. -/
theorem invariant_event_blockSwap (k : Delta) (A : Set (InfMat p))
    (hA : ∀ (N : ℕ) (B C : IntegralGL p N), (action p B C) ⁻¹' A = A)
    (F : Finset NoiseIndex) :
    ∃ σ : NoiseIndex ≃ NoiseIndex,
      Disjoint (F : Set NoiseIndex) (σ '' (F : Set NoiseIndex)) ∧
      MeasurePreserving (fun ω : Noise p => fun i => ω (σ i)) (noiseLaw p) (noiseLaw p) ∧
      (fun ω : Noise p => fun i => ω (σ i)) ⁻¹' ((randomEntry p k) ⁻¹' A) =
        (randomEntry p k) ⁻¹' A := by
  obtain ⟨M, hM⟩ := exists_blockSwapNoiseIndex_disjoint F
  exact ⟨blockSwapNoiseIndex M, hM, noiseLaw_measurePreserving_blockSwapNoise p M,
    randomEntry_preimage_blockSwapNoise p M k A hA⟩

end PadicHua
