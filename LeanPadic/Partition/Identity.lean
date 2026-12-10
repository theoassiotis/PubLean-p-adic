module

public import LeanPadic.Definitions
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring

/-! Finite conjugate-partition identities for Lemma 3.2 of
arXiv:2009.04762v2, printed page 11. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace PadicHua

/-- Every padded row is bounded by the first row. -/
theorem partition_row_le_height (lam : Partition) (j : ℕ) :
    lam.val j ≤ partitionHeight lam :=
  lam.property.1 (Nat.zero_le j)

/-- A decreasing predicate cuts out an initial segment of a finite range. -/
private theorem filter_range_prefix (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ a b : ℕ, a ≤ b → P b → P a) (n : ℕ) :
    (Finset.range n).filter P = Finset.range ((Finset.range n).filter P).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : P n
    · have hf : (Finset.range n).filter P = Finset.range n := by
        apply Finset.filter_eq_self.mpr
        intro j hj
        exact hP j n (Nat.le_of_lt (Finset.mem_range.mp hj)) hn
      simp [Finset.range_add_one, Finset.filter_insert, hn, hf]
    · simpa [Finset.range_add_one, Finset.filter_insert, hn] using ih

/-- The rows meeting a fixed column are exactly an initial segment. -/
theorem partition_column_rows (lam : Partition) (i : ℕ) :
    ((Finset.range (partitionLength lam)).filter (fun j => i + 1 ≤ lam.val j)) =
      Finset.range (columnLength lam i) := by
  exact filter_range_prefix (fun j => i + 1 ≤ lam.val j)
    (fun a b hab hb => hb.trans (lam.property.1 hab)) _

/-- Membership in a column is equivalent to lying below its length. -/
theorem partition_mem_column_iff (lam : Partition) (i j : ℕ) :
    j < columnLength lam i ↔ j < partitionLength lam ∧ i + 1 ≤ lam.val j := by
  simpa only [Finset.mem_filter, Finset.mem_range] using
    (show j ∈ Finset.range (columnLength lam i) ↔
      j ∈ (Finset.range (partitionLength lam)).filter (fun j => i + 1 ≤ lam.val j) by
      rw [partition_column_rows])

/-- Column lengths decrease with the column index. -/
theorem columnLength_antitone (lam : Partition) : Antitone (columnLength lam) := by
  intro i k hik
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  exact ⟨hj.1, le_trans (Nat.add_le_add_right hik 1) hj.2⟩

/-- A column contains at most one cell per row. -/
theorem columnLength_le_length (lam : Partition) (i : ℕ) :
    columnLength lam i ≤ partitionLength lam := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- Columns beyond the first-row bound are empty. -/
theorem columnLength_eq_zero_of_height_le (lam : Partition) (i : ℕ)
    (hi : partitionHeight lam ≤ i) : columnLength lam i = 0 := by
  unfold columnLength
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro j hj hp
  have hb := partition_row_le_height lam j
  omega

/-- The sum of the first `n` positive odd integers is `n²`. -/
private theorem sum_first_odds (n : ℕ) :
    (∑ j ∈ Finset.range n, (2 * j + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Summing a constant weight along a row counts its cells. -/
private theorem partition_row_cells (lam : Partition) (j w : ℕ) :
    (∑ i ∈ Finset.range (partitionHeight lam),
      if i + 1 ≤ lam.val j then w else 0) = w * lam.val j := by
  have hf : (Finset.range (partitionHeight lam)).filter (fun i => i + 1 ≤ lam.val j) =
      Finset.range (lam.val j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have hb := partition_row_le_height lam j
    omega
  rw [← Finset.sum_filter, hf]
  simp [Nat.mul_comm]

/-- Lemma 3.2(1), expressed with zero-based row indices. The proof sums the
odd row weights over cells, exchanges the two finite sums, and uses that every
column is a prefix of rows. -/
theorem lemma32_partition_identity (lam : Partition) :
    (∑ j ∈ Finset.range (partitionLength lam), (2 * j + 1) * lam.val j) =
      columnSquareSum lam := by
  calc
    _ = ∑ j ∈ Finset.range (partitionLength lam),
          ∑ i ∈ Finset.range (partitionHeight lam),
            if i + 1 ≤ lam.val j then 2 * j + 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (partition_row_cells lam j (2 * j + 1)).symm
    _ = ∑ i ∈ Finset.range (partitionHeight lam),
          ∑ j ∈ Finset.range (partitionLength lam),
            if i + 1 ≤ lam.val j then 2 * j + 1 else 0 := Finset.sum_comm
    _ = columnSquareSum lam := by
      unfold columnSquareSum
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter, partition_column_rows, sum_first_odds]

/-- Counting cells by rows or columns gives the same partition size. -/
theorem partition_size_eq_sum_columns (lam : Partition) :
    partitionSize lam =
      ∑ i ∈ Finset.range (partitionHeight lam), columnLength lam i := by
  unfold partitionSize
  calc
    _ = ∑ j ∈ Finset.range (partitionLength lam),
          ∑ i ∈ Finset.range (partitionHeight lam),
            if i + 1 ≤ lam.val j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simpa using (partition_row_cells lam j 1).symm
    _ = ∑ i ∈ Finset.range (partitionHeight lam),
          ∑ j ∈ Finset.range (partitionLength lam),
            if i + 1 ≤ lam.val j then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      simp [columnLength]

/-- Equivalent size-plus-twice-the-row-statistic form of Lemma 3.2(1). -/
theorem columnSquareSum_eq_size_add_twice (lam : Partition) :
    columnSquareSum lam = partitionSize lam +
      2 * ∑ j ∈ Finset.range (partitionLength lam), j * lam.val j := by
  rw [← lemma32_partition_identity]
  unfold partitionSize
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

end PadicHua
