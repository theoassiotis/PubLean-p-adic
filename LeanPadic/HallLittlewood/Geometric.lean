module

public import LeanPadic.QSeries
public import Mathlib.Data.Fin.Tuple.Sort

/-! Direct specialization of the Hall–Littlewood symmetrization at
geometric alphabets. This file proves cancellation of nonidentity terms. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace PadicHua

/-- A nonidentity permutation has an adjacent inversion in its inverse order. -/
theorem perm_inverse_adjacent_descent {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : σ ≠ 1) :
    ∃ k : Fin n, σ.symm k.succ < σ.symm k.castSucc := by
  by_contra hn
  push Not at hn
  have hm : Monotone σ.symm := Fin.monotone_iff_le_succ.mpr hn
  have heq : σ.symm = 1 := (Equiv.Perm.monotone_iff σ.symm).mp hm
  apply hσ
  apply Equiv.ext
  intro i
  have hi := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => τ (σ i)) heq
  simpa only [Equiv.symm_apply_apply, Equiv.Perm.one_apply] using hi.symm

/-- Every nonidentity geometric-alphabet interaction product vanishes. -/
theorem geometric_permutation_factor_eq_zero {N : ℕ} (t c : ℝ)
    (σ : Equiv.Perm (Fin N)) (hσ : σ ≠ 1) :
    (∏ i : Fin N, ∏ j : Fin N, if i < j then
      ((c * t ^ (σ i).val) - t * (c * t ^ (σ j).val)) /
        ((c * t ^ (σ i).val) - (c * t ^ (σ j).val)) else 1) = 0 := by
  cases N with
  | zero => exact (hσ (Subsingleton.elim _ _)).elim
  | succ n =>
    obtain ⟨k, hk⟩ := perm_inverse_adjacent_descent σ hσ
    apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm k.succ))
    apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm k.castSucc))
    rw [ite_eq_left hk]
    simp only [Equiv.apply_symm_apply, Fin.val_succ, Fin.val_castSucc]
    have hz : c * t ^ (k.val + 1) - t * (c * t ^ k.val) = 0 := by
      rw [pow_succ]
      ring
    rw [hz, zero_div]

/-- The symmetrization at a geometric alphabet has only its identity term. -/
theorem hallLittlewoodP_geometric_single_term (t c : ℝ) (lam : Partition) (N : ℕ)
    (hN : partitionLength lam ≤ N) :
    hallLittlewoodP t lam N (fun i => c * t ^ i.val) =
      ((∏ i : Fin N, (c * t ^ i.val) ^ lam.val i.val) *
        (∏ i : Fin N, ∏ j : Fin N, if i < j then
          ((c * t ^ i.val) - t * (c * t ^ j.val)) /
            ((c * t ^ i.val) - (c * t ^ j.val)) else 1)) /
        hallLittlewoodV t lam N := by
  unfold hallLittlewoodP
  rw [ite_eq_left hN]
  congr 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
  · rfl
  · intro σ hmem hσ
    rw [geometric_permutation_factor_eq_zero t c σ hσ, mul_zero]
  · simp

/-- Each geometric interaction depends only on the positive index difference. -/
theorem geometric_pair_ratio {t c : ℝ} (ht : 0 < t) (hc : c ≠ 0)
    {i j : ℕ} (hij : i < j) :
    ((c * t ^ i) - t * (c * t ^ j)) / ((c * t ^ i) - (c * t ^ j)) =
      (1 - t ^ (j - i + 1)) / (1 - t ^ (j - i)) := by
  have hpow : t ^ j = t ^ i * t ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  have hnum : c * t ^ i - t * (c * t ^ j) = c * t ^ i * (1 - t ^ (j - i + 1)) := by
    rw [hpow, pow_succ]
    ring
  have hden : c * t ^ i - c * t ^ j = c * t ^ i * (1 - t ^ (j - i)) := by
    rw [hpow]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hc (pow_ne_zero _ ht.ne'))]

/-- The interaction product in one row telescopes. -/
theorem geometric_row_product {t c : ℝ} (ht : 0 < t) (ht1 : t < 1) (hc : c ≠ 0)
    (N i : ℕ) (hi : i < N) :
    (∏ j ∈ Finset.range N, if i < j then
      ((c * t ^ i) - t * (c * t ^ j)) / ((c * t ^ i) - (c * t ^ j)) else 1) =
      (1 - t ^ (N - i)) / (1 - t) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hiN : i < N
    · rw [Finset.prod_range_succ, ite_eq_left hiN, ih hiN,
        geometric_pair_ratio ht hc hiN]
      have hd : N + 1 - i = N - i + 1 := by omega
      have hn : 1 - t ^ (N - i) ≠ 0 := ne_of_gt (sub_pos.mpr
        (pow_lt_one₀ ht.le ht1 (by omega)))
      rw [hd]
      field_simp
    · have hieq : i = N := by omega
      subst i
      have hall : (∏ j ∈ Finset.range (N + 1), if N < j then
          ((c * t ^ N) - t * (c * t ^ j)) / ((c * t ^ N) - (c * t ^ j)) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        rw [ite_eq_right (show ¬ N < j by have := Finset.mem_range.mp hj; omega)]
      rw [hall, show N + 1 - N = 1 by omega, pow_one]
      exact (div_self (ne_of_gt (sub_pos.mpr ht1))).symm

/-- The full geometric Vandermonde quotient is an explicit q-factorial. -/
theorem geometric_interaction_product {t c : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hc : c ≠ 0) (N : ℕ) :
    (∏ i : Fin N, ∏ j : Fin N, if i < j then
      ((c * t ^ i.val) - t * (c * t ^ j.val)) /
        ((c * t ^ i.val) - (c * t ^ j.val)) else 1) =
      qPochhammer t t N / (1 - t) ^ N := by
  have hrow (i : Fin N) : (∏ j : Fin N, if i < j then
      ((c * t ^ i.val) - t * (c * t ^ j.val)) /
        ((c * t ^ i.val) - (c * t ^ j.val)) else 1) =
      (1 - t ^ (N - i.val)) / (1 - t) := by
    change (∏ j : Fin N, if i.val < j.val then _ else _) = _
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => if i.val < j then
      ((c * t ^ i.val) - t * (c * t ^ j)) / ((c * t ^ i.val) - (c * t ^ j)) else 1)]
    exact geometric_row_product ht ht1 hc N i.val i.isLt
  simp_rw [hrow]
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hrev := Equiv.prod_comp Fin.revPerm (fun i : Fin N => 1 - t ^ (i.val + 1))
  have heq : Finset.prod Finset.univ (fun i : Fin N => 1 - t ^ (N - i.val)) =
      Finset.prod Finset.univ (fun i : Fin N => 1 - t ^ (i.val + 1)) := by
    convert hrev using 1
    apply Finset.prod_congr rfl
    intro i hi
    congr 2
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have := i.isLt
    omega
  rw [heq, Fin.prod_univ_eq_prod_range (fun i : ℕ => 1 - t ^ (i + 1))]
  unfold qPochhammer
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_succ']

end PadicHua
