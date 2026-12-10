module

public import LeanPadic.Singular.Scalar
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.LinearAlgebra.Matrix.Basis

/-! Construction prerequisites for the existence part of Lemma 1.3.
Only checked constructions are exported; the full decomposition is not yet
asserted in this module. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module
namespace PadicHua

/-- A linear section splits a module into its kernel and range. -/
def kernelRangeEquiv {R M P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup P]
    [Module R M] [Module R P] (F : M →ₗ[R] P) (s : LinearMap.range F →ₗ[R] M)
    (hs : F.rangeRestrict.comp s = LinearMap.id) :
    (LinearMap.ker F × LinearMap.range F) ≃ₗ[R] M where
  toFun x := (x.1 : M) + s x.2
  invFun x := (⟨x - s (F.rangeRestrict x), by
    change F (x - s (F.rangeRestrict x)) = 0
    have h := congrArg Subtype.val (LinearMap.congr_fun hs (F.rangeRestrict x))
    change F (s (F.rangeRestrict x)) = F x at h
    rw [map_sub, h, sub_self]⟩, F.rangeRestrict x)
  left_inv x := by
    have h := LinearMap.congr_fun hs x.2
    change F.rangeRestrict (s x.2) = x.2 at h
    have hx : F.rangeRestrict (x.1 : M) = 0 := by
      apply Subtype.ext
      exact x.1.property
    apply Prod.ext
    · apply Subtype.ext
      simp only [map_add, hx, zero_add, h]
      abel
    · simp only [map_add, hx, zero_add, h]
  right_inv x := by
    change x - s (F.rangeRestrict x) + s (F.rangeRestrict x) = x
    exact sub_add_cancel _ _
  map_add' x y := by simp; abel
  map_smul' a x := by simp [smul_add]

/-- Every square linear map over the p-adic integers has bases in which it is
diagonal, allowing zero diagonal entries. This is an unsorted integral normal
form; scalar normalization and exponent ordering are separate steps. -/
theorem exists_diagonal_bases (p : ℕ) [Fact p.Prime] (N : ℕ)
    (F : (Fin N → ℤ_[p]) →ₗ[ℤ_[p]] (Fin N → ℤ_[p])) :
    ∃ (bD bT : Basis (Fin N) ℤ_[p] (Fin N → ℤ_[p])) (d : Fin N → ℤ_[p]),
      ∀ j, F (bD j) = d j • bT j := by
  let b := Pi.basisFun ℤ_[p] (Fin N)
  obtain ⟨r, snf⟩ := (LinearMap.range F).smithNormalForm b
  obtain ⟨t, bK⟩ := (LinearMap.ker F).basisOfPid b
  have : Module.Free ℤ_[p] (LinearMap.range F) := Module.Free.of_basis snf.bN
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let e := kernelRangeEquiv F s hs
  let bD0 := (bK.prod snf.bN).map e
  let q0 : (Fin t ⊕ Fin r) ≃ Fin N := bD0.indexEquiv b
  let bD := bD0.reindex q0
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin r => q0 (Sum.inr i)) snf.f
    (q0.injective.comp Sum.inr_injective) snf.f.injective
  let bT := snf.bM.reindex q.symm
  let d : Fin N → ℤ_[p] := fun j => Sum.elim (fun _ => 0) snf.a (q0.symm j)
  refine ⟨bD, bT, d, ?_⟩
  intro j
  obtain ⟨a, rfl⟩ := q0.surjective j
  cases a with
  | inl i =>
    simp [bD, bD0, e, kernelRangeEquiv, d, Basis.reindex_apply, Basis.map_apply]
  | inr i =>
    have h := congrArg Subtype.val (LinearMap.congr_fun hs (snf.bN i))
    change F (s (snf.bN i)) = (snf.bN i : Fin N → ℤ_[p]) at h
    rw [snf.snf i] at h
    simpa [bD, bD0, bT, e, kernelRangeEquiv, d, Basis.reindex_apply,
      Basis.map_apply, hq] using h

/-- An integral square matrix admits an unsorted diagonal decomposition with
integral invertible left and right factors. -/
theorem exists_integral_diagonal_decomposition (p : ℕ) [Fact p.Prime] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℤ_[p]) :
    ∃ (B C : IntegralGL p N) (d : Fin N → ℤ_[p]),
      A = B.val * Matrix.diagonal d * C.val := by
  let b := Pi.basisFun ℤ_[p] (Fin N)
  let F := Matrix.toLin' A
  obtain ⟨bD, bT, d, hd⟩ := exists_diagonal_bases p N F
  let B : IntegralGL p N := ⟨b.toMatrix bT, bT.toMatrix b,
    b.toMatrix_mul_toMatrix_flip bT, bT.toMatrix_mul_toMatrix_flip b⟩
  let C : IntegralGL p N := ⟨bD.toMatrix b, b.toMatrix bD,
    bD.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip bD⟩
  refine ⟨B, C, d, ?_⟩
  have hdiag : LinearMap.toMatrix bD bT F = Matrix.diagonal d := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [LinearMap.toMatrix_apply, hd]
    · simp [LinearMap.toMatrix_apply, hd, hij]
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b bD b bT F
  rw [hdiag] at h
  have hF : LinearMap.toMatrix b b F = A := by
    change LinearMap.toMatrix (Pi.basisFun ℤ_[p] (Fin N))
      (Pi.basisFun ℤ_[p] (Fin N)) (Matrix.toLin' A) = A
    simpa only [LinearMap.toMatrix_eq_toMatrix'] using LinearMap.toMatrix'_toLin' A
  rw [hF] at h
  exact h.symm

end PadicHua
