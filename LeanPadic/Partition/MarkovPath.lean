module

public import LeanPadic.Partition.Identity
public import LeanPadic.QSeries

/-! Finite path weights and equation (8), arXiv:2009.04762v2. These algebraic
identities do not assert normalization or a probability law. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace PadicHua

/-- A column splits into the next column and rows of exactly its height. -/
theorem columnLength_eq_multiplicity_add_next (lam : Partition) (i : ℕ) :
    columnLength lam i = multiplicity lam (i + 1) + columnLength lam (i + 1) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.range (partitionLength lam)).filter (fun j => i + 1 ≤ lam.val j))
    (fun j => lam.val j = i + 1)
  have hleft : ((Finset.range (partitionLength lam)).filter
      (fun j => i + 1 ≤ lam.val j)).filter (fun j => lam.val j = i + 1) =
      (Finset.range (partitionLength lam)).filter (fun j => lam.val j = i + 1) := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hj, hge⟩, heq⟩
      exact ⟨hj, heq⟩
    · rintro ⟨hj, heq⟩
      exact ⟨⟨hj, by omega⟩, heq⟩
  have hright : ((Finset.range (partitionLength lam)).filter
      (fun j => i + 1 ≤ lam.val j)).filter (fun j => ¬ lam.val j = i + 1) =
      (Finset.range (partitionLength lam)).filter (fun j => i + 1 + 1 ≤ lam.val j) := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hj, hge⟩, hne⟩
      exact ⟨hj, by omega⟩
    · rintro ⟨hj, hge⟩
      exact ⟨⟨hj, by omega⟩, by omega⟩
  rw [hleft, hright] at h
  exact h.symm

/-- Multiplicities are the consecutive differences of column lengths. -/
theorem multiplicity_eq_columnLength_sub (lam : Partition) (i : ℕ) :
    multiplicity lam (i + 1) = columnLength lam i - columnLength lam (i + 1) := by
  rw [columnLength_eq_multiplicity_add_next]
  omega

private theorem prod_nonzero_ratios (b : ℕ → ℝ) (hb : ∀ n, b n ≠ 0) (n : ℕ) :
    (∏ i ∈ Finset.range n, b i / b (i + 1)) = b 0 / b n := by
  induction n with
  | zero => simp [hb]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [hb]

private theorem column_exponent_sum (s : ℝ) (lam : Partition) :
    (∑ i ∈ Finset.range (partitionHeight lam),
      (-(columnLength lam i : ℝ) ^ 2 - s * columnLength lam i)) =
      -(columnSquareSum lam : ℝ) - s * partitionSize lam := by
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    partition_size_eq_sum_columns]
  simp only [columnSquareSum, Nat.cast_sum, Nat.cast_pow]

private theorem column_exponent_shift (s : ℝ) (lam : Partition) :
    (-(columnLength lam 0 : ℝ) ^ 2 - s * columnLength lam 0) +
      (∑ i ∈ Finset.range (partitionHeight lam),
        (-(columnLength lam (i + 1) : ℝ) ^ 2 - s * columnLength lam (i + 1))) =
      -(columnSquareSum lam : ℝ) - s * partitionSize lam := by
  have hz : columnLength lam (partitionHeight lam) = 0 :=
    columnLength_eq_zero_of_height_le lam _ le_rfl
  rw [add_comm, ← Finset.sum_range_succ' (fun i =>
    (-(columnLength lam i : ℝ) ^ 2 - s * columnLength lam i)),
    Finset.sum_range_succ, hz]
  simpa using column_exponent_sum s lam

/-- Multiplying the initial weight and all transitions of a partition's finite
column path gives exactly equation (8). This is a finite algebraic identity. -/
theorem markov_path_weight_eq_partitionWeight (p : ℕ) [Fact p.Prime]
    {s : ℝ} (hs : -1 < s) (lam : Partition) :
    initialWeight p s (columnLength lam 0) *
      (∏ i ∈ Finset.range (partitionHeight lam),
        transitionWeight p s (columnLength lam i) (columnLength lam (i + 1))) =
      partitionWeight p s lam := by
  let c : ℕ → ℕ := columnLength lam
  let b : ℕ → ℝ := fun i =>
    qPochhammer (q p) (q p) (c i) * qPochhammer (a p s) (q p) (c i)
  let r : ℕ → ℝ := fun i => (p : ℝ) ^ (-(c i : ℝ) ^ 2 - s * c i)
  let d : ℕ → ℝ := fun i => qPochhammer (q p) (q p) (multiplicity lam (i + 1))
  have hb (i : ℕ) : b i ≠ 0 :=
    ne_of_gt (mul_pos (q_pochhammer_pos p (c i)) (a_pochhammer_pos p hs (c i)))
  have ht (i : ℕ) : transitionWeight p s (c i) (c (i + 1)) =
      (r (i + 1) / d i) * (b i / b (i + 1)) := by
    have hle : c (i + 1) ≤ c i := columnLength_antitone lam (Nat.le_succ i)
    simp only [transitionWeight, hle, reduceIte]
    dsimp [r, d, b, c]
    rw [← multiplicity_eq_columnLength_sub]
    ring
  have hprod : (∏ i ∈ Finset.range (partitionHeight lam),
      transitionWeight p s (c i) (c (i + 1))) =
      ((∏ i ∈ Finset.range (partitionHeight lam), r (i + 1)) /
        ∏ i ∈ Finset.range (partitionHeight lam), d i) *
        (b 0 / b (partitionHeight lam)) := by
    simp_rw [ht]
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, prod_nonzero_ratios b hb]
  have hz : c (partitionHeight lam) = 0 :=
    columnLength_eq_zero_of_height_le lam _ le_rfl
  have hbH : b (partitionHeight lam) = 1 := by
    simp only [b, hz, qPochhammer_zero, one_mul]
  have hp : (0 : ℝ) < p := lt_trans zero_lt_one (prime_real_one_lt p)
  have hr : r 0 * (∏ i ∈ Finset.range (partitionHeight lam), r (i + 1)) =
      (p : ℝ) ^ (-(columnSquareSum lam : ℝ) - s * partitionSize lam) := by
    dsimp only [r, c]
    rw [← Real.rpow_sum_of_pos hp, ← Real.rpow_add hp, column_exponent_shift]
  have hi : initialWeight p s (c 0) =
      r 0 * qPochhammerInf (a p s) (q p) / b 0 := rfl
  change initialWeight p s (c 0) *
    (∏ i ∈ Finset.range (partitionHeight lam),
      transitionWeight p s (c i) (c (i + 1))) = _
  calc
    _ = qPochhammerInf (a p s) (q p) *
          (r 0 * ∏ i ∈ Finset.range (partitionHeight lam), r (i + 1)) /
          (∏ i ∈ Finset.range (partitionHeight lam), d i) := by
      rw [hi, hprod, hbH, div_one]
      field_simp [hb 0]
    _ = partitionWeight p s lam := by
      rw [hr]
      rfl

end PadicHua
