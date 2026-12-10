module

public import LeanPadic.Singular.Existence
public import LeanPadic.Singular.Scaling
public import Mathlib.Data.Fin.Tuple.Sort

/-! Existence of the ordered integral singular decomposition in Lemma 1.3 of
arXiv:2009.04762v2, including singular matrices and dimension zero. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Diagonal integral units form an integral invertible matrix. -/
def diagonalIntegralGL {N : ℕ} (u : Fin N → ℤ_[p]ˣ) : IntegralGL p N where
  val := Matrix.diagonal (fun j => (u j : ℤ_[p]))
  inv := Matrix.diagonal (fun j => (↑((u j)⁻¹) : ℤ_[p]))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp

/-- Clearing denominators extends the integral diagonal decomposition to the
field, before choosing normalized p-powers for the diagonal. -/
theorem exists_field_diagonal_decomposition {N : ℕ} (Z : FinMat p N) :
    ∃ (B C : IntegralGL p N) (d : Fin N → ℚ_[p]),
      Z = rationalMatrix p B * Matrix.diagonal d * rationalMatrix p C := by
  obtain ⟨m, A, hA, hZ⟩ := exists_integral_scaling p Z
  obtain ⟨B, C, d, hd⟩ := exists_integral_diagonal_decomposition p A
  refine ⟨B, C, fun j => (p : ℚ_[p]) ^ (-(m : ℤ)) * (d j : ℚ_[p]), ?_⟩
  rw [hZ, hd, map_mul, map_mul]
  change (p : ℚ_[p]) ^ (-(m : ℤ)) •
    (rationalMatrix p B * PadicInt.Coe.ringHom.mapMatrix (Matrix.diagonal d) * rationalMatrix p C) = _
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 1
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

/-- Every finite field matrix has an integral decomposition with an unsorted
list of extended integer exponents. -/
theorem exists_unsorted_singular_decomposition {N : ℕ} (Z : FinMat p N) :
    ∃ (B C : IntegralGL p N) (k : Fin N → Exponent),
      Z = rationalMatrix p B * Matrix.diagonal (fun j => diagEntry p (k j)) * rationalMatrix p C := by
  obtain ⟨B, C, d, hd⟩ := exists_field_diagonal_decomposition p Z
  choose k u hu using fun j => exists_unit_mul_diagEntry p (d j)
  refine ⟨B * diagonalIntegralGL p u, C, k, ?_⟩
  have hU : rationalMatrix p (diagonalIntegralGL p u) =
      Matrix.diagonal (fun j => (u j : ℚ_[p])) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [rationalMatrix, diagonalIntegralGL]
    · simp [rationalMatrix, diagonalIntegralGL, hij]
  have hdiag : Matrix.diagonal d = rationalMatrix p (diagonalIntegralGL p u) *
      Matrix.diagonal (fun j => diagEntry p (k j)) := by
    rw [hU, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    exact hu j
  rw [hd, hdiag, rationalMatrix_mul]
  simp only [Matrix.mul_assoc]

/-- A permutation of the rows of the identity is integral and invertible. -/
def permutationIntegralGL {N : ℕ} (σ : Equiv.Perm (Fin N)) : IntegralGL p N where
  val := (1 : Matrix (Fin N) (Fin N) ℤ_[p]).submatrix σ id
  inv := (1 : Matrix (Fin N) (Fin N) ℤ_[p]).submatrix σ.symm id
  val_inv := by
    change (1 : Matrix (Fin N) (Fin N) ℤ_[p]).submatrix σ (Equiv.refl _) * _ = 1
    rw [Matrix.one_submatrix_mul]
    simp
  inv_val := by
    change (1 : Matrix (Fin N) (Fin N) ℤ_[p]).submatrix σ.symm (Equiv.refl _) * _ = 1
    rw [Matrix.one_submatrix_mul]
    simp

@[simp] theorem rationalMatrix_permutationIntegralGL {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    rationalMatrix p (permutationIntegralGL p σ) =
      (1 : FinMat p N).submatrix σ id := by
  have h : PadicInt.Coe.ringHom.mapMatrix
      (1 : Matrix (Fin N) (Fin N) ℤ_[p]) = (1 : FinMat p N) :=
    map_one PadicInt.Coe.ringHom.mapMatrix
  exact congrArg (fun M : FinMat p N => M.submatrix σ id) h

/-- Simultaneous row and column permutation permutes the diagonal. -/
theorem permutation_conjugate_diagonal {N : ℕ} (σ : Equiv.Perm (Fin N))
    (d : Fin N → ℚ_[p]) :
    rationalMatrix p (permutationIntegralGL p σ) * Matrix.diagonal d *
      rationalMatrix p (permutationIntegralGL p σ)⁻¹ = Matrix.diagonal (d ∘ σ) := by
  have hinv : (permutationIntegralGL p σ)⁻¹ = permutationIntegralGL p σ.symm := by
    apply Units.ext
    rfl
  rw [hinv, rationalMatrix_permutationIntegralGL, rationalMatrix_permutationIntegralGL]
  change (1 : FinMat p N).submatrix σ (Equiv.refl _) * Matrix.diagonal d *
    (1 : FinMat p N).submatrix σ.symm id = _
  rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
  simp only [Function.id_comp, Function.comp_id,
    Matrix.submatrix_submatrix, Equiv.symm_symm]
  exact Matrix.submatrix_diagonal d σ σ.injective

/-- Existence in Lemma 1.3: every finite matrix admits the ordered
integral singular decomposition, including zero and singular matrices. -/
theorem singularNumbersExist {N : ℕ} (Z : FinMat p N) :
    ∃ k : DeltaN N, singularWitness p Z k := by
  obtain ⟨B, C, a, ha⟩ := exists_unsorted_singular_decomposition p Z
  let σ : Equiv.Perm (Fin N) := Tuple.sort (α := OrderDual Exponent) a
  have hanti : Antitone (fun j => a (σ j)) :=
    Tuple.monotone_sort (α := OrderDual Exponent) a
  let k : DeltaN N := ⟨fun j => a (σ j), hanti⟩
  let P := permutationIntegralGL p σ
  refine ⟨k, B * P⁻¹, P * C, ?_⟩
  have hd : Matrix.diagonal (fun j => diagEntry p (k.val j)) =
      rationalMatrix p P * Matrix.diagonal (fun j => diagEntry p (a j)) * rationalMatrix p P⁻¹ := by
    exact (permutation_conjugate_diagonal p σ (fun j => diagEntry p (a j))).symm
  rw [hd, rationalMatrix_mul, rationalMatrix_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (rationalMatrix p P⁻¹),
    rationalMatrix_inv_mul, Matrix.one_mul]
  simpa only [← Matrix.mul_assoc, rationalMatrix_mul_inv, Matrix.mul_one] using ha

end PadicHua
