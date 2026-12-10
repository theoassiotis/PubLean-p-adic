module

public import LeanPadic.Partition.Identity
public import LeanPadic.Partition.Coding
public import LeanPadic.QSeries

/-! Exact finite-variable multiplicity normalization for the 
Hall–Littlewood symmetrization, including its zero-part multiplicity. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace PadicHua

/-- The partition length is exactly the first zero part. -/
theorem partitionLength_le_iff_row_eq_zero (lam : Partition) (j : ℕ) :
    partitionLength lam ≤ j ↔ lam.val j = 0 := by
  constructor
  · exact partition_zero_of_length_le lam j
  · intro hj
    apply Nat.find_min'
    intro i hi
    exact Nat.eq_zero_of_le_zero ((lam.property.1 hi).trans_eq hj)

/-- Zero multiplicity among the first `N` padded rows. -/
theorem multiplicityWithin_zero (lam : Partition) (N : ℕ) :
    multiplicityWithin lam N 0 = N - partitionLength lam := by
  have hf : (Finset.range N).filter (fun j => lam.val j = 0) =
      Finset.Ico (partitionLength lam) N := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    rw [← partitionLength_le_iff_row_eq_zero]
    omega
  unfold multiplicityWithin
  rw [hf, Nat.card_Ico]

/-- Positive multiplicities are unaffected by padding beyond the partition length. -/
theorem multiplicityWithin_pos (lam : Partition) {N i : ℕ}
    (hN : partitionLength lam ≤ N) (hi : 0 < i) :
    multiplicityWithin lam N i = multiplicity lam i := by
  unfold multiplicityWithin multiplicity
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hjN, heq⟩
    have hjL : j < partitionLength lam := by
      by_contra hn
      rw [partition_zero_of_length_le lam j (Nat.le_of_not_gt hn)] at heq
      omega
    exact ⟨hjL, heq⟩
  · rintro ⟨hjL, heq⟩
    exact ⟨hjL.trans_le hN, heq⟩

/-- All multiplicities, including zero, total the number of variables. -/
theorem sum_multiplicityWithin (lam : Partition) (N : ℕ) :
    (∑ i ∈ Finset.range (partitionHeight lam + 1), multiplicityWithin lam N i) = N := by
  have hmaps : ∀ j ∈ Finset.range N, lam.val j ∈ Finset.range (partitionHeight lam + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (partition_row_le_height lam j))
  have h := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))
  simpa only [multiplicityWithin, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_range] using h

/-- A block in `v_lambda` is a q-factorial divided by a power of `1-t`. -/
theorem hallLittlewoodV_block (t : ℝ) (m : ℕ) :
    (∏ j ∈ Finset.range m, (1 - t ^ (j + 1)) / (1 - t)) =
      qPochhammer t t m / (1 - t) ^ m := by
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_range]
  congr 1
  unfold qPochhammer
  apply Finset.prod_congr rfl
  intro j hj
  rw [pow_succ']

/-- Exact finite-variable normalization, including the essential `N-length`
zero multiplicity and the product of positive multiplicity factorials. -/
theorem hallLittlewoodV_eq (t : ℝ) (lam : Partition) (N : ℕ)
    (hN : partitionLength lam ≤ N) :
    hallLittlewoodV t lam N =
      qPochhammer t t (N - partitionLength lam) * hallLittlewoodB t lam / (1 - t) ^ N := by
  unfold hallLittlewoodV
  simp_rw [hallLittlewoodV_block]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_multiplicityWithin]
  congr 1
  rw [Finset.prod_range_succ']
  simp_rw [multiplicityWithin_pos lam hN (Nat.succ_pos _)]
  rw [multiplicityWithin_zero]
  unfold hallLittlewoodB
  ring

/-- Finite-variable normalization is nonzero in the genuine geometric range. -/
theorem hallLittlewoodV_ne_zero {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (lam : Partition) (N : ℕ) (hN : partitionLength lam ≤ N) :
    hallLittlewoodV t lam N ≠ 0 := by
  rw [hallLittlewoodV_eq t lam N hN]
  apply div_ne_zero
  · apply mul_ne_zero
    · exact ne_of_gt (qPochhammer_pos ht.le ht1 ht.le ht1 _)
    · exact ne_of_gt (Finset.prod_pos (fun i hi => qPochhammer_pos ht.le ht1 ht.le ht1 _))
  · exact pow_ne_zero _ (ne_of_gt (sub_pos.mpr ht1))

end PadicHua
