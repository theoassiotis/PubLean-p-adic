module

public import LeanPadic.Definitions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fin.Embedding

/-! Deterministic completion of integral primitive row frames. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace PadicHua

/-- A unit column minor has distinct selected columns. -/
theorem injective_of_unit_column_minor {R : Type*} [CommRing R] [Nontrivial R]
    {r N : ℕ} (A : Matrix (Fin r) (Fin N) R) (f : Fin r → Fin N)
    (hf : IsUnit (A.submatrix id f)) : Function.Injective f := by
  intro i j hij
  by_contra hne
  have hzero : (A.submatrix id f).det = 0 :=
    Matrix.det_zero_of_column_eq hne (fun k => by simp [Matrix.submatrix_apply, hij])
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hf).ne_zero hzero

/-- Complete a primitive frame, placing its rows at the selected column indices. -/
theorem exists_unit_completion_at_minor {R : Type*} [CommRing R]
    {r N : ℕ} (A : Matrix (Fin r) (Fin N) R) (f : Fin r ↪ Fin N)
    (hf : IsUnit (A.submatrix id f)) :
    ∃ B : (Matrix (Fin N) (Fin N) R)ˣ, ∀ i j, B.val (f i) j = A i j := by
  let C := {j : Fin N // j ∉ Set.range f}
  let e : Fin r ⊕ C ≃ Fin N :=
    (Equiv.sumCongr f.toEquivRange (Equiv.refl C)).trans (Equiv.Set.sumCompl (Set.range f))
  have he (i : Fin r) : e (Sum.inl i) = f i := rfl
  let D : Matrix (Fin r ⊕ C) (Fin r ⊕ C) R :=
    Matrix.fromBlocks (A.submatrix id f) (A.submatrix id Subtype.val) 0 1
  have hD : IsUnit D := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    dsimp [D]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hf
  let M : Matrix (Fin N) (Fin N) R := D.submatrix e.symm e.symm
  have hM : IsUnit M := (Matrix.isUnit_submatrix_equiv e.symm e.symm).mpr hD
  obtain ⟨B, hB⟩ := hM
  refine ⟨B, ?_⟩
  intro i j
  rw [hB]
  change D (e.symm (f i)) (e.symm j) = A i j
  rw [← he i, e.symm_apply_apply]
  obtain ⟨k, rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  cases k <;> rfl

/-- A primitive row frame can occupy any prescribed distinct rows of a unit matrix. -/
theorem exists_unit_completion_rows {R : Type*} [CommRing R] [Nontrivial R]
    {r N : ℕ} (A : Matrix (Fin r) (Fin N) R) (f : Fin r → Fin N)
    (hf : IsUnit (A.submatrix id f)) (g : Fin r ↪ Fin N) :
    ∃ B : (Matrix (Fin N) (Fin N) R)ˣ, ∀ i j, B.val (g i) j = A i j := by
  let f' : Fin r ↪ Fin N := ⟨f, injective_of_unit_column_minor A f hf⟩
  obtain ⟨B, hB⟩ := exists_unit_completion_at_minor A f' hf
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair g f g.injective f'.injective
  have hM : IsUnit (B.val.submatrix σ (Equiv.refl (Fin N))) :=
    (Matrix.isUnit_submatrix_equiv σ (Equiv.refl (Fin N))).mpr B.isUnit
  obtain ⟨C, hC⟩ := hM
  refine ⟨C, ?_⟩
  intro i j
  rw [hC]
  change B.val (σ (g i)) j = A i j
  rw [hσ]
  exact hB i j

/-- A unit minor guarantees enough ambient columns for the row frame. -/
theorem le_of_unit_column_minor {R : Type*} [CommRing R] [Nontrivial R]
    {r N : ℕ} (A : Matrix (Fin r) (Fin N) R) (f : Fin r → Fin N)
    (hf : IsUnit (A.submatrix id f)) : r ≤ N := by
  simpa using Fintype.card_le_of_injective f (injective_of_unit_column_minor A f hf)

variable (p : ℕ) [Fact p.Prime]

/-- Every integral primitive frame extends to the first rows of an integral GL matrix. -/
theorem exists_integralGL_completion {r N : ℕ}
    (A : Matrix (Fin r) (Fin N) ℤ_[p]) (f : Fin r → Fin N)
    (hf : IsUnit (A.submatrix id f)) (hrN : r ≤ N) :
    ∃ B : IntegralGL p N, ∀ i j, B.val (Fin.castLE hrN i) j = A i j :=
  exists_unit_completion_rows A f hf (Fin.castLEEmb hrN)

/-- The same completion with the dimension bound obtained from the unit minor. -/
theorem exists_integralGL_completion_of_unit_minor {r N : ℕ}
    (A : Matrix (Fin r) (Fin N) ℤ_[p]) (f : Fin r → Fin N)
    (hf : IsUnit (A.submatrix id f)) :
    ∃ hrN : r ≤ N, ∃ B : IntegralGL p N,
      ∀ i j, B.val (Fin.castLE hrN i) j = A i j := by
  have hrN := le_of_unit_column_minor A f hf
  exact ⟨hrN, exists_integralGL_completion p A f hf hrN⟩

end PadicHua
