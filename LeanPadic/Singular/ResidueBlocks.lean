module

public import LeanPadic.Singular.StabilizerCount
public import LeanPadic.Singular.ParabolicCount
public import Mathlib.RingTheory.ZMod.LocalRing

/-! Reduction of constrained prime-power residue matrices to finite-field
parabolic matrices, including genuine surjectivity and reflection of units. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Literal reduction from a nontrivial prime-power residue ring to the residue field. -/
def primePowerResidueHom (M : ℕ) (hM : M ≠ 0) : ZMod (p ^ M) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hM) (ZMod p)

theorem primePowerResidueHom_isUnit_iff (M : ℕ) (hM : M ≠ 0)
    (x : ZMod (p ^ M)) : IsUnit (primePowerResidueHom p M hM x) ↔ IsUnit x := by
  let : IsLocalHom (primePowerResidueHom p M hM) := ZMod.isLocalHom_castHom_pow hM
  exact isUnit_map_iff _ _

/-- Reduction modulo p detects matrix invertibility over any positive precision. -/
theorem primePowerResidueHom_matrix_isUnit_iff (N M : ℕ) (hM : M ≠ 0)
    (A : Matrix (Fin N) (Fin N) (ZMod (p ^ M))) :
    IsUnit ((primePowerResidueHom p M hM).mapMatrix A) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  exact primePowerResidueHom_isUnit_iff p M hM A.det

/-- The actual additive group of entrywise depth-constrained residue matrices. -/
def constrainedResidueAddSubgroup (N M : ℕ) (d : Fin N → Fin N → ℕ) :
    AddSubgroup (Matrix (Fin N) (Fin N) (ZMod (p ^ M))) where
  carrier := {A | ∀ i j, A i j ∈ residueDivisibilitySubgroup p M (d i j)}
  zero_mem' := fun i j => (residueDivisibilitySubgroup p M (d i j)).zero_mem
  add_mem' := fun hA hB i j => (residueDivisibilitySubgroup p M (d i j)).add_mem (hA i j) (hB i j)
  neg_mem' := fun hA i j => (residueDivisibilitySubgroup p M (d i j)).neg_mem (hA i j)

/-- Positive entry depths force zero entries after reduction to the field. -/
def depthPatternAddSubgroup (N : ℕ) (d : Fin N → Fin N → ℕ) :
    AddSubgroup (Matrix (Fin N) (Fin N) (ZMod p)) where
  carrier := {A | ∀ i j, 0 < d i j → A i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB i j hd
    simp only [Matrix.add_apply, hA i j hd, hB i j hd, add_zero]
  neg_mem' := by
    intro A hA i j hd
    simp only [Matrix.neg_apply, hA i j hd, neg_zero]

theorem primePowerResidueHom_eq_zero_of_depth (M : ℕ) (hM : M ≠ 0)
    (d : ℕ) (hd : 0 < d) (x : ZMod (p ^ M))
    (hx : x ∈ residueDivisibilitySubgroup p M d) : primePowerResidueHom p M hM x = 0 := by
  obtain ⟨y, rfl⟩ := (mem_residueDivisibilitySubgroup_iff p M d x).mp hx
  simp [map_mul, map_pow, map_natCast, hd.ne']

/-- Entrywise reduction, restricted to the actual depth-constrained additive groups. -/
def constrainedResidueReductionHom (N M : ℕ) (hM : M ≠ 0)
    (d : Fin N → Fin N → ℕ) :
    constrainedResidueAddSubgroup p N M d →+ depthPatternAddSubgroup p N d where
  toFun A := ⟨(primePowerResidueHom p M hM).mapMatrix A.val,
    fun i j hd => primePowerResidueHom_eq_zero_of_depth p M hM (d i j) hd _ (A.property i j)⟩
  map_zero' := Subtype.ext (map_zero (primePowerResidueHom p M hM).mapMatrix)
  map_add' A B := Subtype.ext (map_add (primePowerResidueHom p M hM).mapMatrix A.val B.val)

/-- Every allowed residue-field pattern lifts to an actual constrained matrix:
zero-depth entries lift by their natural representatives, positive-depth entries by zero. -/
theorem constrainedResidueReductionHom_surjective (N M : ℕ) (hM : M ≠ 0)
    (d : Fin N → Fin N → ℕ) :
    Function.Surjective (constrainedResidueReductionHom p N M hM d) := by
  let : NeZero (p ^ M) := ⟨pow_ne_zero M (Fact.out : p.Prime).ne_zero⟩
  intro A
  let B : Matrix (Fin N) (Fin N) (ZMod (p ^ M)) :=
    fun i j => if d i j = 0 then ((A.val i j).val : ZMod (p ^ M)) else 0
  have hB : B ∈ constrainedResidueAddSubgroup p N M d := by
    intro i j
    by_cases hd : d i j = 0
    · apply (mem_residueDivisibilitySubgroup_iff p M (d i j) (B i j)).mpr
      exact ⟨B i j, by simp [hd]⟩
    · simpa only [B, hd, ite_false] using
        (residueDivisibilitySubgroup p M (d i j)).zero_mem
  refine ⟨⟨B, hB⟩, ?_⟩
  apply Subtype.ext
  ext i j
  change primePowerResidueHom p M hM (B i j) = A.val i j
  by_cases hd : d i j = 0
  · simp [B, hd]
  · have hz : A.val i j = 0 := A.property i j (Nat.pos_of_ne_zero hd)
    simp [B, hd, hz]

/-- The actual spectrum-depth zero pattern is exactly the parabolic block pattern. -/
theorem mem_depthPattern_iff_blockTriangular {N : ℕ} (k : IntegerSpectrum N)
    (A : Matrix (Fin N) (Fin N) (ZMod p)) :
    A ∈ depthPatternAddSubgroup p N (stabilizerEntryDepth k) ↔
      A.BlockTriangular (fun i => OrderDual.toDual (k.val i)) := by
  change (∀ i j, 0 < (k.val j - k.val i).toNat → A i j = 0) ↔
    ∀ i j, k.val i < k.val j → A i j = 0
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  have h : 0 < (k.val j - k.val i).toNat ↔ k.val i < k.val j := by omega
  rw [h]

/-- Greater divisibility depth gives a smaller residue subgroup. -/
theorem residueDivisibilitySubgroup_le (M : ℕ) {d e : ℕ} (hde : d ≤ e) :
    residueDivisibilitySubgroup p M e ≤ residueDivisibilitySubgroup p M d := by
  intro x hx
  obtain ⟨y, hy⟩ := (mem_residueDivisibilitySubgroup_iff p M e x).mp hx
  apply (mem_residueDivisibilitySubgroup_iff p M d x).mpr
  refine ⟨(p : ZMod (p ^ M)) ^ (e - d) * y, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hde]
  exact hy

/-- Requiring zero reduction adds precisely one unit of minimum divisibility depth. -/
theorem mem_divisibility_max_one_iff (M : ℕ) (hM : M ≠ 0) (d : ℕ)
    (x : ZMod (p ^ M)) :
    x ∈ residueDivisibilitySubgroup p M (max 1 d) ↔
      x ∈ residueDivisibilitySubgroup p M d ∧ primePowerResidueHom p M hM x = 0 := by
  have hz : primePowerResidueHom p M hM x = 0 ↔
      x ∈ residueDivisibilitySubgroup p M 1 := by
    change x ∈ (primePowerResidueHom p M hM).toAddMonoidHom.ker ↔ _
    rw [residueRingHom_ker_eq_divisibility]
  constructor
  · intro hx
    exact ⟨residueDivisibilitySubgroup_le p M (le_max_right 1 d) hx,
      hz.mpr (residueDivisibilitySubgroup_le p M (le_max_left 1 d) hx)⟩
  · rintro ⟨hd, hzero⟩
    rcases le_total 1 d with h | h
    · rw [max_eq_right h]
      exact hd
    · rw [max_eq_left h]
      exact hz.mp hzero

/-- The actual reduction kernel consists of independent entries with depths `max 1 d`. -/
def constrainedResidueKernelEquiv (N M : ℕ) (hM : M ≠ 0) (d : Fin N → Fin N → ℕ) :
    (constrainedResidueReductionHom p N M hM d).ker ≃
      {A : Matrix (Fin N) (Fin N) (ZMod (p ^ M)) //
        ∀ i j, A i j ∈ residueDivisibilitySubgroup p M (max 1 (d i j))} where
  toFun A := ⟨A.val.val, fun i j => (mem_divisibility_max_one_iff p M hM (d i j) _).mpr
    ⟨A.val.property i j, congrArg
      (fun B : depthPatternAddSubgroup p N d => B.val i j)
      (AddMonoidHom.mem_ker.mp A.property)⟩⟩
  invFun A := ⟨⟨A.val, fun i j =>
    ((mem_divisibility_max_one_iff p M hM (d i j) _).mp (A.property i j)).1⟩, by
      apply AddMonoidHom.mem_ker.mpr
      apply Subtype.ext
      ext i j
      exact ((mem_divisibility_max_one_iff p M hM (d i j) _).mp (A.property i j)).2⟩
  left_inv _A := rfl
  right_inv _A := rfl

/-- The exact finite cardinal of the actual constrained reduction kernel. -/
theorem card_constrainedResidueReductionHom_ker (N M : ℕ) (hM : M ≠ 0)
    (d : Fin N → Fin N → ℕ) (hd : ∀ i j, d i j ≤ M) :
    Nat.card (constrainedResidueReductionHom p N M hM d).ker =
      p ^ (∑ i : Fin N, ∑ j : Fin N, (M - max 1 (d i j))) := by
  rw [Nat.card_congr (constrainedResidueKernelEquiv p N M hM d),
    card_constrainedResidueMatrix_pow p N M (fun i j => max 1 (d i j))]
  intro i j
  exact max_le (Nat.pos_of_ne_zero hM) (hd i j)

end PadicHua
