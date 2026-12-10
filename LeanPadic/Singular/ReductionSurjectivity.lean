module

public import LeanPadic.Singular.DoubleCoset
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! Surjectivity of actual integral general-linear reduction modulo every prime
power. This discharges a finite-quotient adapter for Proposition 3.1's volume
problem; it does not compute the diagonal-conjugation stabilizer count. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace PadicHua

variable (p : ℕ) [Fact p.Prime]

/-- Every prime-power residue has a literal natural-number p-adic lift. -/
theorem toZModPow_surjective (M : ℕ) :
    Function.Surjective (PadicInt.toZModPow M : ℤ_[p] →+* ZMod (p ^ M)) := by
  let : NeZero (p ^ M) := ⟨pow_ne_zero M (Fact.out : p.Prime).ne_zero⟩
  intro a
  refine ⟨(a.val : ℤ_[p]), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- Reduction modulo a nontrivial prime power reflects scalar units. -/
theorem toZModPow_isLocalHom {M : ℕ} (hM : M ≠ 0) :
    IsLocalHom (PadicInt.toZModPow M : ℤ_[p] →+* ZMod (p ^ M)) := by
  let : Fact (1 < p ^ M) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hM⟩
  exact IsLocalHom.of_surjective _ (toZModPow_surjective p M)

/-- Every invertible matrix modulo `p^M` lifts to an actual integral invertible
matrix, including zero dimension and the trivial modulus `p^0=1`. -/
theorem integralGLReductionHom_surjective (N M : ℕ) :
    Function.Surjective (integralGLReductionHom p N M) := by
  cases M with
  | zero =>
    let : Subsingleton (ZMod (p ^ 0)) := by
      simpa only [pow_zero] using (inferInstance : Subsingleton (ZMod 1))
    intro B
    refine ⟨1, ?_⟩
    apply Units.ext
    ext i j
    exact Subsingleton.elim _ _
  | succ M =>
    let : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let : IsLocalHom (PadicInt.toZModPow (M + 1) : ℤ_[p] →+* ZMod (p ^ (M + 1))) :=
      toZModPow_isLocalHom p (Nat.succ_ne_zero M)
    intro B
    let A : Matrix (Fin N) (Fin N) ℤ_[p] := fun i j => ((B.val i j).val : ℤ_[p])
    have hA : (PadicInt.toZModPow (M + 1)).mapMatrix A = B.val := by
      ext i j
      exact (map_natCast (PadicInt.toZModPow (M + 1)) (B.val i j).val).trans
        (ZMod.natCast_zmod_val (B.val i j))
    have hdet : IsUnit A.det := by
      apply isUnit_of_map_unit (PadicInt.toZModPow (M + 1)) A.det
      rw [RingHom.map_det, hA]
      exact Matrix.isUnits_det_units B
    have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
    refine ⟨hunit.unit, ?_⟩
    apply Units.ext
    change (PadicInt.toZModPow (M + 1)).mapMatrix (hunit.unit.val) = B.val
    rw [hunit.unit_spec, hA]

/-- The finite reduction image is the whole general linear group. -/
theorem integralGLReductionHom_range_eq_top (N M : ℕ) :
    (integralGLReductionHom p N M).range = ⊤ :=
  MonoidHom.range_eq_top.mpr (integralGLReductionHom_surjective p N M)

/-- The reduction-image cardinal in the stabilizer-index ratio is the full
finite general-linear cardinal. This does not evaluate the numerical count. -/
theorem integralGLReductionHom_range_card (N M : ℕ) :
    Nat.card (integralGLReductionHom p N M).range =
      Nat.card ((Matrix (Fin N) (Fin N) (ZMod (p ^ M)))ˣ) := by
  rw [integralGLReductionHom_range_eq_top]
  exact Nat.card_congr (Subgroup.topEquiv.toEquiv)

end PadicHua
