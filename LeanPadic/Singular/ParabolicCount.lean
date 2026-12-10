module

public import LeanPadic.Singular.DoubleCoset
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Finite-field parabolic matrix counts for the diagonal stabilizer index. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

abbrev SpectrumLabels {N : ℕ} (k : IntegerSpectrum N) :=
  (Finset.univ.image k.val : Finset ℤ)
abbrev SpectrumBlock {N : ℕ} (k : IntegerSpectrum N) (v : SpectrumLabels k) :=
  {i : Fin N // k.val i = v.val}
abbrev StrictSpectrumPosition {N : ℕ} (k : IntegerSpectrum N) :=
  {ij : Fin N × Fin N // k.val ij.2 < k.val ij.1}

/-- A block-triangular field matrix is invertible exactly when its equal-exponent blocks are. -/
theorem isUnit_iff_spectrumBlocks {N : ℕ} (k : IntegerSpectrum N)
    (A : Matrix (Fin N) (Fin N) (ZMod p))
    (hA : A.BlockTriangular (fun i => OrderDual.toDual (k.val i))) :
    IsUnit A ↔ ∀ v : SpectrumLabels k, IsUnit (A.toSquareBlock k.val v.val) := by
  have hd : A.det = ∏ v ∈ Finset.univ.image k.val, (A.toSquareBlock k.val v).det := hA.det
  rw [Matrix.isUnit_iff_isUnit_det, hd, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact ⟨fun h v => h v.val v.property, fun h v hv => h ⟨v, hv⟩⟩

/-- Assemble independent diagonal blocks and strict upper-block entries. -/
def assembleSpectrumMatrix {N : ℕ} (k : IntegerSpectrum N)
    (D : ∀ v : SpectrumLabels k, Matrix (SpectrumBlock k v) (SpectrumBlock k v) (ZMod p))
    (x : StrictSpectrumPosition k → ZMod p) : Matrix (Fin N) (Fin N) (ZMod p) :=
  fun i j => if he : k.val i = k.val j then
    D ⟨k.val i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      ⟨i, rfl⟩ ⟨j, he.symm⟩
    else if hlt : k.val j < k.val i then x ⟨(i, j), hlt⟩ else 0

theorem assembleSpectrumMatrix_blockTriangular {N : ℕ} (k : IntegerSpectrum N)
    (D : ∀ v : SpectrumLabels k, Matrix (SpectrumBlock k v) (SpectrumBlock k v) (ZMod p))
    (x : StrictSpectrumPosition k → ZMod p) :
    (assembleSpectrumMatrix p k D x).BlockTriangular (fun i => OrderDual.toDual (k.val i)) := by
  intro i j hij
  have h : k.val i < k.val j := hij
  simp [assembleSpectrumMatrix, ne_of_lt h, not_lt_of_ge h.le]

@[simp] theorem assembleSpectrumMatrix_squareBlock {N : ℕ} (k : IntegerSpectrum N)
    (D : ∀ v : SpectrumLabels k, Matrix (SpectrumBlock k v) (SpectrumBlock k v) (ZMod p))
    (x : StrictSpectrumPosition k → ZMod p) (v : SpectrumLabels k) :
    (assembleSpectrumMatrix p k D x).toSquareBlock k.val v.val = D v := by
  rcases v with ⟨v, hv⟩
  ext ⟨i, hi⟩ ⟨j, hj⟩
  change k.val i = v at hi
  change k.val j = v at hj
  subst v
  simp [Matrix.toSquareBlock_def, assembleSpectrumMatrix, hj]

/-- The invertible block-triangular ensemble has independent invertible
blocks and arbitrary strict upper-block entries. -/
def parabolicMatrixEquiv {N : ℕ} (k : IntegerSpectrum N) :
    {A : Matrix (Fin N) (Fin N) (ZMod p) //
      A.BlockTriangular (fun i => OrderDual.toDual (k.val i)) ∧ IsUnit A} ≃
    (∀ v : SpectrumLabels k,
      {A : Matrix (SpectrumBlock k v) (SpectrumBlock k v) (ZMod p) // IsUnit A}) ×
        (StrictSpectrumPosition k → ZMod p) where
  toFun A := ⟨fun v => ⟨A.val.toSquareBlock k.val v.val,
    (isUnit_iff_spectrumBlocks p k A.val A.property.1).mp A.property.2 v⟩,
    fun ij => A.val ij.val.1 ij.val.2⟩
  invFun y := ⟨assembleSpectrumMatrix p k (fun v => (y.1 v).val) y.2,
    assembleSpectrumMatrix_blockTriangular p k _ _,
    (isUnit_iff_spectrumBlocks p k _ (assembleSpectrumMatrix_blockTriangular p k _ _)).mpr
      (fun v => by rw [assembleSpectrumMatrix_squareBlock]; exact (y.1 v).property)⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    by_cases he : k.val i = k.val j
    · simp [assembleSpectrumMatrix, he, Matrix.toSquareBlock_def]
    · by_cases hlt : k.val j < k.val i
      · simp [assembleSpectrumMatrix, he, hlt]
      · have h : k.val i < k.val j := lt_of_le_of_ne (le_of_not_gt hlt) he
        have hz : A.val i j = 0 := A.property.1 h
        simp [assembleSpectrumMatrix, he, hlt, hz]
  right_inv y := by
    apply Prod.ext
    · funext v
      apply Subtype.ext
      change (assembleSpectrumMatrix p k (fun v => (y.1 v).val) y.2).toSquareBlock k.val v.val = _
      exact assembleSpectrumMatrix_squareBlock p k _ _ v
    · funext ij
      have hne : k.val ij.val.1 ≠ k.val ij.val.2 := ne_of_gt ij.property
      simp [assembleSpectrumMatrix, hne, ij.property]

/-- Exact finite-field parabolic count: arbitrary strict upper-block entries
and independent invertible equal-exponent diagonal blocks. -/
theorem card_parabolicMatrix {N : ℕ} (k : IntegerSpectrum N) :
    Nat.card {A : Matrix (Fin N) (Fin N) (ZMod p) //
      A.BlockTriangular (fun i => OrderDual.toDual (k.val i)) ∧ IsUnit A} =
      p ^ Nat.card (StrictSpectrumPosition k) *
        ∏ v ∈ Finset.univ.image k.val,
          Nat.card (Matrix {i : Fin N // k.val i = v} {i : Fin N // k.val i = v} (ZMod p))ˣ := by
  rw [Nat.card_congr (parabolicMatrixEquiv p k), Nat.card_prod, Nat.card_pi,
    Nat.card_fun, Nat.card_zmod, mul_comm]
  congr 1
  calc
    _ = ∏ v : SpectrumLabels k, Nat.card
        (Matrix (SpectrumBlock k v) (SpectrumBlock k v) (ZMod p))ˣ := by
      apply Finset.prod_congr rfl
      intro v hv
      exact Nat.card_congr (unitsEquivIsUnit _).symm
    _ = _ := Finset.prod_coe_sort (Finset.univ.image k.val)
      (fun v : ℤ => Nat.card (Matrix {i : Fin N // k.val i = v}
        {i : Fin N // k.val i = v} (ZMod p))ˣ)

/-- An equal-exponent block has exactly the multiplicity as its dimension. -/
theorem card_spectrumBlock {N : ℕ} (k : IntegerSpectrum N) (v : ℤ) :
    Fintype.card {i : Fin N // k.val i = v} = finiteMultiplicity k v := by
  simp [finiteMultiplicity, Fintype.card_subtype]

/-- Reindexing identifies the actual equality block with its multiplicity-sized matrix ring. -/
theorem card_spectrumBlockUnits {N : ℕ} (k : IntegerSpectrum N) (v : ℤ) :
    Nat.card (Matrix {i : Fin N // k.val i = v} {i : Fin N // k.val i = v} (ZMod p))ˣ =
      Nat.card (Matrix (Fin (finiteMultiplicity k v)) (Fin (finiteMultiplicity k v)) (ZMod p))ˣ := by
  let e := Fintype.equivFinOfCardEq (card_spectrumBlock k v)
  exact Nat.card_congr
    (Units.mapEquiv (Matrix.reindexRingEquiv (ZMod p) e).toMulEquiv).toEquiv

/-- The normalized finite-field GL count for an actual equal-exponent block,
using the `finiteMultiplicity`, including absent exponent values. -/
theorem normalized_card_spectrumBlockUnits {N : ℕ} (k : IntegerSpectrum N) (v : ℤ) :
    (Nat.card (Matrix {i : Fin N // k.val i = v} {i : Fin N // k.val i = v} (ZMod p))ˣ : ℝ) *
      ((p : ℝ)⁻¹) ^ (finiteMultiplicity k v * finiteMultiplicity k v) =
        qPochhammer (q p) (q p) (finiteMultiplicity k v) := by
  rw [card_spectrumBlockUnits]
  exact normalized_card_GL_real p (finiteMultiplicity k v)

end PadicHua
