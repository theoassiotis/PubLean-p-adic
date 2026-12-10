module

public import LeanPadic.Haar.MatrixInvariance
public import Mathlib.Analysis.Normed.Group.Ultra

/-! Invariance of the intrinsic all-minors gamma under integral changes of
basis. This supports Definition 1.4 of arXiv:2009.04762v2; identifying this
intrinsic definition with the singular-number product is a separate calculation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Classical NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Every minor included in the definition is bounded by gamma. -/
theorem minor_nnnorm_le_gamma {N : ℕ} (Z : FinMat p N) (r : Fin (N + 1))
    (f g : Fin r.val → Fin N) : ‖(Z.submatrix f g).det‖₊ ≤ gamma p N Z := by
  unfold gamma
  apply Finset.le_sup_of_le (Finset.mem_univ r)
  apply Finset.le_sup_of_le (Finset.mem_univ f)
  exact Finset.le_sup (f := fun g : Fin r.val → Fin N => ‖(Z.submatrix f g).det‖₊)
    (Finset.mem_univ g)

/-- The empty minor ensures gamma is at least one, including dimension zero. -/
theorem one_le_gamma {N : ℕ} (Z : FinMat p N) : 1 ≤ gamma p N Z := by
  simpa using minor_nnnorm_le_gamma p Z (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1))
    (Fin.elim0 : Fin 0 → Fin N) (Fin.elim0 : Fin 0 → Fin N)

/-- Row-multilinearity expands rectangular products over all row choices. -/
theorem det_submatrix_mul_left {N r : ℕ} (A Z : FinMat p N)
    (f g : Fin r → Fin N) :
    ((A * Z).submatrix f g).det =
      ∑ h : Fin r → Fin N, (∏ i, A (f i) (h i)) * (Z.submatrix h g).det := by
  have hm := (Matrix.detRowAlternating (R := ℚ_[p]) (n := Fin r)).toMultilinearMap.map_sum
    (fun (i : Fin r) (j : Fin N) => A (f i) j • (fun k : Fin r => Z j (g k)))
  change (Matrix.detRowAlternating (fun i => ∑ j : Fin N,
    A (f i) j • (fun k : Fin r => Z j (g k)))) = _ at hm
  calc
    _ = Matrix.detRowAlternating (fun i => ∑ j : Fin N,
        A (f i) j • (fun k : Fin r => Z j (g k))) := by
      congr 1
      ext i j
      simp [Matrix.mul_apply]
    _ = ∑ h : Fin r → Fin N,
        Matrix.detRowAlternating (fun i => A (f i) (h i) •
          (fun k : Fin r => Z (h i) (g k))) := hm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h hh
      exact Matrix.det_mul_column (fun i => A (f i) (h i)) (Z.submatrix h g)

/-- A bound on gamma is equivalent to the same bound on all its minors. -/
theorem gamma_le_iff {N : ℕ} (Z : FinMat p N) (a : ℝ≥0) :
    gamma p N Z ≤ a ↔ ∀ (r : Fin (N + 1)) (f g : Fin r.val → Fin N),
      ‖(Z.submatrix f g).det‖₊ ≤ a := by
  simp only [gamma, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

@[simp] theorem gamma_transpose {N : ℕ} (Z : FinMat p N) :
    gamma p N Z.transpose = gamma p N Z := by
  have h (W : FinMat p N) : gamma p N W.transpose ≤ gamma p N W := by
    apply (gamma_le_iff p W.transpose _).mpr
    intro r f g
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
    exact minor_nnnorm_le_gamma p W r g f
  exact le_antisymm (h Z) (by simpa only [Matrix.transpose_transpose] using h Z.transpose)

/-- Gamma is continuous as a finite maximum of norms of polynomial minors. -/
theorem continuous_gamma (N : ℕ) : Continuous (gamma p N) := by
  have h : ∀ (r : Fin (N + 1)) (f g : Fin r.val → Fin N),
      Continuous (fun Z : FinMat p N => ‖(Z.submatrix f g).det‖₊) := by
    intro r f g
    exact (continuous_matrix (fun i j =>
      (continuous_apply (g j)).comp (continuous_apply (f i)))).matrix_det.nnnorm
  have h' := Continuous.finset_sup (s := Finset.univ) (fun (r : Fin (N + 1)) _ =>
    Continuous.finset_sup (s := Finset.univ) (fun (f : Fin r.val → Fin N) _ =>
      Continuous.finset_sup (s := Finset.univ) (fun (g : Fin r.val → Fin N) _ => h r f g)))
  convert h' using 1
  funext Z
  simp only [Finset.sup_apply]
  rfl

/-- Multiplication by an integral matrix cannot increase gamma. -/
theorem gamma_mul_left_le_of_integral {N : ℕ} (A Z : FinMat p N)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : gamma p N (A * Z) ≤ gamma p N Z := by
  unfold gamma at ⊢
  apply Finset.sup_le
  intro r hr
  apply Finset.sup_le
  intro f hf
  apply Finset.sup_le
  intro g hg
  rw [det_submatrix_mul_left]
  apply IsUltrametricDist.nnnorm_sum_le_of_forall_le
  intro h hh
  rw [nnnorm_mul]
  have hprod : ‖∏ i : Fin r.val, A (f i) (h i)‖₊ ≤ 1 := by
    rw [nnnorm_prod]
    apply Finset.prod_le_one
    intro i hi
    exact hA (f i) (h i)
  exact (mul_le_of_le_one_left (zero_le) hprod).trans (minor_nnnorm_le_gamma p Z r h g)

/-- Right multiplication by an integral matrix cannot increase gamma. -/
theorem gamma_mul_right_le_of_integral {N : ℕ} (Z A : FinMat p N)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : gamma p N (Z * A) ≤ gamma p N Z := by
  calc
    _ = gamma p N (Z * A).transpose := (gamma_transpose p (Z * A)).symm
    _ = gamma p N (A.transpose * Z.transpose) := by rw [Matrix.transpose_mul]
    _ ≤ gamma p N Z.transpose := gamma_mul_left_le_of_integral p _ _ (fun i j => hA j i)
    _ = _ := gamma_transpose p Z

/-- The finite action cannot increase gamma. -/
theorem gamma_finiteAction_le {N : ℕ} (B C : IntegralGL p N) (Z : FinMat p N) :
    gamma p N (finiteAction p B C Z) ≤ gamma p N Z := by
  exact (gamma_mul_right_le_of_integral p (rationalMatrix p B * Z)
    (rationalMatrix p C⁻¹) (fun i j => (C⁻¹.val i j).property)).trans
      (gamma_mul_left_le_of_integral p (rationalMatrix p B) Z (fun i j => (B.val i j).property))

/-- Gamma is invariant under the integral changes of basis. -/
theorem gamma_finiteAction {N : ℕ} (B C : IntegralGL p N) (Z : FinMat p N) :
    gamma p N (finiteAction p B C Z) = gamma p N Z := by
  apply le_antisymm (gamma_finiteAction_le p B C Z)
  have h := gamma_finiteAction_le p B⁻¹ C⁻¹ (finiteAction p B C Z)
  have hinv := (finiteActionAddEquiv p B C).left_inv Z
  change finiteAction p B⁻¹ C⁻¹ (finiteAction p B C Z) = Z at hinv
  rwa [hinv] at h

end PadicHua
