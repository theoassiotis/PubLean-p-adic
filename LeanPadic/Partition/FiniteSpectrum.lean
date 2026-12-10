module

public import LeanPadic.Partition.Identity
public import LeanPadic.Partition.Coding
public import LeanPadic.Partition.Stability

/-! Finite integer-spectrum combinatorics underlying Lemma 3.2 of
arXiv:2009.04762v2, printed page 11. Positive and reversed negative parts
are converted explicitly into the padded partition representation. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace PadicHua

/-- Extend a finite antitone natural tuple by zeros. -/
def finiteAntitonePartition {N : ℕ} (f : Fin N → ℕ) (hf : Antitone f) : Partition :=
  ⟨fun j => if hj : j < N then f ⟨j, hj⟩ else 0, by
    constructor
    · intro a b hab
      by_cases hb : b < N
      · have ha : a < N := hab.trans_lt hb
        simp only [dite_eq_left ha, dite_eq_left hb]
        exact hf hab
      · simp only [dite_eq_right hb]
        exact Nat.zero_le _
    · exact ⟨N, fun j hj => by simp only [dite_eq_right (Nat.not_lt.mpr hj)]⟩⟩

@[simp] theorem finiteAntitonePartition_apply {N : ℕ} (f : Fin N → ℕ)
    (hf : Antitone f) (j : Fin N) :
    (finiteAntitonePartition f hf).val j.val = f j := by
  simp only [finiteAntitonePartition, dite_eq_left j.isLt]

theorem finiteAntitonePartition_length_le {N : ℕ} (f : Fin N → ℕ) (hf : Antitone f) :
    partitionLength (finiteAntitonePartition f hf) ≤ N := by
  apply Nat.find_min'
  intro j hj
  simp only [finiteAntitonePartition, dite_eq_right (Nat.not_lt.mpr hj)]

theorem integerSpectrum_positive_parts_antitone {N : ℕ} (k : IntegerSpectrum N) :
    Antitone (fun j : Fin N => (k.val j).toNat) :=
  fun _ _ h => Int.toNat_le_toNat (k.property h)

theorem integerSpectrum_negative_parts_antitone {N : ℕ} (k : IntegerSpectrum N) :
    Antitone (fun j : Fin N => (-k.val j.rev).toNat) :=
  fun _ _ h => Int.toNat_le_toNat (neg_le_neg (k.property (Fin.rev_le_rev.mpr h)))

/-- The nonnegative parts of an integer spectrum, padded by zero. -/
def positiveSpectrumPartition {N : ℕ} (k : IntegerSpectrum N) : Partition :=
  finiteAntitonePartition (fun j => (k.val j).toNat)
    (integerSpectrum_positive_parts_antitone k)

/-- The absolute negative parts in reverse index order, padded by zero. -/
def negativeSpectrumPartition {N : ℕ} (k : IntegerSpectrum N) : Partition :=
  finiteAntitonePartition (fun j => (-k.val j.rev).toNat)
    (integerSpectrum_negative_parts_antitone k)

/-- Number of finite exponents at least `i+1`. -/
def integerPositiveColumnLength {N : ℕ} (k : IntegerSpectrum N) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => (i + 1 : ℤ) ≤ k.val j)).card

/-- Number of finite exponents at most `-(i+1)`. -/
def integerNegativeColumnLength {N : ℕ} (k : IntegerSpectrum N) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => k.val j ≤ -(i + 1 : ℤ))).card

/-- A padded tuple's column count agrees with its finite tuple count. -/
theorem finiteAntitonePartition_columnLength {N : ℕ} (f : Fin N → ℕ)
    (hf : Antitone f) (i : ℕ) :
    columnLength (finiteAntitonePartition f hf) i =
      (Finset.univ.filter (fun j : Fin N => i + 1 ≤ f j)).card := by
  let lam := finiteAntitonePartition f hf
  have hL : partitionLength lam ≤ N := finiteAntitonePartition_length_le f hf
  symm
  apply Finset.card_bij (fun j hj => j.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hrow : i + 1 ≤ lam.val j.val := by simpa [lam] using hj
    have hjL : j.val < partitionLength lam := by
      by_contra hn
      rw [partition_zero_of_length_le lam _ (Nat.le_of_not_gt hn)] at hrow
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjL, hrow⟩
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    let jf : Fin N := ⟨j, hj.1.trans_le hL⟩
    refine ⟨jf, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← finiteAntitonePartition_apply f hf jf]
    exact hj.2

private theorem finiteAntitonePartition_sum {N : ℕ} (f : Fin N → ℕ)
    (hf : Antitone f) (w : ℕ → ℕ) :
    (∑ j ∈ Finset.range (partitionLength (finiteAntitonePartition f hf)),
      w j * (finiteAntitonePartition f hf).val j) =
      ∑ j : Fin N, w j.val * f j := by
  let lam := finiteAntitonePartition f hf
  have hL : partitionLength lam ≤ N := finiteAntitonePartition_length_le f hf
  calc
    _ = ∑ j ∈ Finset.range N, w j * lam.val j := by
      apply Finset.sum_subset (Finset.range_mono hL)
      intro j hj hjL
      have hle : partitionLength lam ≤ j := by
        simpa only [Finset.mem_range, not_lt] using hjL
      change w j * lam.val j = 0
      rw [partition_zero_of_length_le lam j hle, mul_zero]
    _ = ∑ j : Fin N, w j.val * f j := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [lam, finiteAntitonePartition_apply]

/-- Finite natural-tuple form of the conjugate-square identity. -/
theorem finiteAntitone_weighted_identity {N : ℕ} (f : Fin N → ℕ) (hf : Antitone f) :
    (∑ j : Fin N, (2 * j.val + 1) * f j) =
      ∑ i ∈ Finset.range (partitionHeight (finiteAntitonePartition f hf)),
        (Finset.univ.filter (fun j : Fin N => i + 1 ≤ f j)).card ^ 2 := by
  rw [← finiteAntitonePartition_sum f hf (fun j => 2 * j + 1),
    lemma32_partition_identity]
  simp only [columnSquareSum, finiteAntitonePartition_columnLength]

/-- Exact compatibility between positive integer columns and padded partitions. -/
theorem positiveSpectrumPartition_columnLength {N : ℕ} (k : IntegerSpectrum N) (i : ℕ) :
    columnLength (positiveSpectrumPartition k) i = integerPositiveColumnLength k i := by
  rw [positiveSpectrumPartition, finiteAntitonePartition_columnLength]
  unfold integerPositiveColumnLength
  congr 1
  apply Finset.filter_congr
  intro j hj
  omega

/-- Positive integer columns also agree with the finite `WithBot` spectrum count. -/
theorem integerPositiveColumnLength_eq_finiteColumnLength {N : ℕ}
    (k : IntegerSpectrum N) (i : ℕ) :
    integerPositiveColumnLength k i = finiteColumnLength (integerSpectrumParameter k) i := by
  unfold integerPositiveColumnLength finiteColumnLength integerSpectrumParameter
  congr 1

/-- Exact compatibility of the reversed negative partition with negative columns. -/
theorem negativeSpectrumPartition_columnLength {N : ℕ} (k : IntegerSpectrum N) (i : ℕ) :
    columnLength (negativeSpectrumPartition k) i = integerNegativeColumnLength k i := by
  rw [negativeSpectrumPartition, finiteAntitonePartition_columnLength]
  unfold integerNegativeColumnLength
  apply Finset.card_bij (fun j hj => j.rev)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  · intro a ha b hb hab
    exact Fin.rev_injective hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
    omega

/-- Positive weighted identity in Lemma 3.2(1), with a literal finite height bound. -/
theorem integerSpectrum_positive_weighted_identity {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, (2 * j.val + 1) * (k.val j).toNat) =
      ∑ i ∈ Finset.range (partitionHeight (positiveSpectrumPartition k)),
        integerPositiveColumnLength k i ^ 2 := by
  have h := lemma32_partition_identity (positiveSpectrumPartition k)
  rw [positiveSpectrumPartition, finiteAntitonePartition_sum] at h
  change (∑ j : Fin N, (2 * j.val + 1) * (k.val j).toNat) =
    columnSquareSum (positiveSpectrumPartition k) at h
  simpa only [columnSquareSum, positiveSpectrumPartition_columnLength] using h

/-- Negative weighted identity in Lemma 3.2(2), after reversing the negative parts.
The natural coefficient is `2*(N-1-j)+1`, avoiding truncated integer subtraction. -/
theorem integerSpectrum_negative_weighted_identity {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, (2 * (N - 1 - j.val) + 1) * (-k.val j).toNat) =
      ∑ i ∈ Finset.range (partitionHeight (negativeSpectrumPartition k)),
        integerNegativeColumnLength k i ^ 2 := by
  have h := lemma32_partition_identity (negativeSpectrumPartition k)
  rw [negativeSpectrumPartition, finiteAntitonePartition_sum] at h
  have hrev : (∑ j : Fin N, (2 * (N - 1 - j.val) + 1) * (-k.val j).toNat) =
      ∑ j : Fin N, (2 * j.val + 1) * (-k.val j.rev).toNat := by
    simpa only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Nat.sub_sub, Nat.add_comm] using
      (Equiv.sum_comp Fin.revPerm (fun j : Fin N =>
        (2 * j.val + 1) * (-k.val j.rev).toNat))
  rw [hrev]
  change (∑ j : Fin N, (2 * j.val + 1) * (-k.val j.rev).toNat) =
    columnSquareSum (negativeSpectrumPartition k) at h
  simpa only [columnSquareSum, negativeSpectrumPartition_columnLength] using h

/-- Group the mass of a bounded natural tuple by its strictly positive values. -/
private theorem finiteAntitone_mass_by_multiplicity {N : ℕ} (f : Fin N → ℕ)
    (hf : Antitone f) :
    (∑ j : Fin N, f j) =
      ∑ i ∈ Finset.range (partitionHeight (finiteAntitonePartition f hf)),
        (i + 1) * (Finset.univ.filter (fun j : Fin N => f j = i + 1)).card := by
  let H := partitionHeight (finiteAntitonePartition f hf)
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin N)), f j ∈ Finset.range (H + 1) := by
    intro j hj
    apply Finset.mem_range.mpr
    have hb := partition_row_le_height (finiteAntitonePartition f hf) j.val
    rw [finiteAntitonePartition_apply] at hb
    exact Nat.lt_succ_of_le hb
  have hgroup (i : ℕ) : (∑ j ∈ Finset.univ.filter (fun j : Fin N => f j = i), f j) =
      i * (Finset.univ.filter (fun j : Fin N => f j = i)).card := by
    rw [Finset.sum_const_nat (fun j hj => (Finset.mem_filter.mp hj).2), Nat.mul_comm]
  calc
    _ = ∑ i ∈ Finset.range (H + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => f j = i), f j :=
      (Finset.sum_fiberwise_of_maps_to hmaps f).symm
    _ = ∑ i ∈ Finset.range (H + 1),
        i * (Finset.univ.filter (fun j : Fin N => f j = i)).card := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hgroup i
    _ = _ := by
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_mul, add_zero]
      rfl

/-- Unweighted positive mass identity of Lemma 3.2: sum of parts equals the
sum of each positive integer times its finite multiplicity. -/
theorem integerSpectrum_positive_mass_identity {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, (k.val j).toNat) =
      ∑ i ∈ Finset.range (partitionHeight (positiveSpectrumPartition k)),
        (i + 1) * finiteMultiplicity k (i + 1 : ℤ) := by
  have h := finiteAntitone_mass_by_multiplicity
    (fun j => (k.val j).toNat) (integerSpectrum_positive_parts_antitone k)
  apply h.trans
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  unfold finiteMultiplicity
  congr 1
  apply Finset.filter_congr
  intro j hj
  omega

/-- Negative mass counterpart, with ordinary negative integer multiplicities. -/
theorem integerSpectrum_negative_mass_identity {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, (-k.val j).toNat) =
      ∑ i ∈ Finset.range (partitionHeight (negativeSpectrumPartition k)),
        (i + 1) * finiteMultiplicity k (-(i + 1 : ℤ)) := by
  have h := finiteAntitone_mass_by_multiplicity
    (fun j => (-k.val j.rev).toNat) (integerSpectrum_negative_parts_antitone k)
  have hrev : (∑ j : Fin N, (-k.val j).toNat) =
      ∑ j : Fin N, (-k.val j.rev).toNat := by
    simpa only [Fin.revPerm_apply, Fin.rev_rev] using
      (Equiv.sum_comp Fin.revPerm (fun j : Fin N => (-k.val j.rev).toNat))
  rw [hrev]
  apply h.trans
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  unfold finiteMultiplicity
  apply Finset.card_bij (fun j hj => j.rev)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  · intro a ha b hb hab
    exact Fin.rev_injective hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
    omega

/-- The finite positive height bound, including the zero-dimensional case. -/
theorem positiveSpectrumPartition_height {N : ℕ} (k : IntegerSpectrum N) :
    partitionHeight (positiveSpectrumPartition k) =
      if hN : 0 < N then (k.val ⟨0, hN⟩).toNat else 0 := rfl

/-- The finite negative height bound, including the zero-dimensional case. -/
theorem negativeSpectrumPartition_height {N : ℕ} (k : IntegerSpectrum N) :
    partitionHeight (negativeSpectrumPartition k) =
      if hN : 0 < N then (-k.val (⟨0, hN⟩ : Fin N).rev).toNat else 0 := rfl

/-- Lemma 3.2(1) in the paper's signed integer/indicator notation,
with source row index `j+1` and a literal finite tail-count sum. -/
theorem integerSpectrum_positive_weighted_signed {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, if 0 < k.val j then k.val j * (2 * (j.val : ℤ) + 1) else 0) =
      ∑ i ∈ Finset.range (partitionHeight (positiveSpectrumPartition k)),
        (integerPositiveColumnLength k i : ℤ) ^ 2 := by
  have h : (∑ j : Fin N, (2 * (j.val : ℤ) + 1) * ((k.val j).toNat : ℤ)) =
      ∑ i ∈ Finset.range (partitionHeight (positiveSpectrumPartition k)),
        (integerPositiveColumnLength k i : ℤ) ^ 2 := by
    exact_mod_cast integerSpectrum_positive_weighted_identity k
  calc
    _ = ∑ j : Fin N, (2 * (j.val : ℤ) + 1) * ((k.val j).toNat : ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hp : 0 < k.val j
      · rw [ite_eq_left hp, Int.toNat_of_nonneg hp.le]
        ring
      · have hz : (k.val j).toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hp)
        simp only [ite_eq_right hp, hz, Int.natCast_zero, mul_zero]
    _ = _ := h

/-- Lemma 3.2(2) in the paper's signed integer/indicator notation. Zero-based
indexing changes its coefficient `2j-2N-1` into `2*j.val+1-2*N`. -/
theorem integerSpectrum_negative_weighted_signed {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, if k.val j ≤ 0 then
      k.val j * (2 * (j.val : ℤ) + 1 - 2 * N) else 0) =
      ∑ i ∈ Finset.range (partitionHeight (negativeSpectrumPartition k)),
        (integerNegativeColumnLength k i : ℤ) ^ 2 := by
  have h : (∑ j : Fin N, (2 * ((N - 1 - j.val : ℕ) : ℤ) + 1) *
      ((-k.val j).toNat : ℤ)) =
      ∑ i ∈ Finset.range (partitionHeight (negativeSpectrumPartition k)),
        (integerNegativeColumnLength k i : ℤ) ^ 2 := by
    exact_mod_cast integerSpectrum_negative_weighted_identity k
  calc
    _ = ∑ j : Fin N, (2 * ((N - 1 - j.val : ℕ) : ℤ) + 1) *
        ((-k.val j).toNat : ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hp : k.val j ≤ 0
      · have hn : 0 ≤ -k.val j := neg_nonneg.mpr hp
        have hdiff : ((N - 1 - j.val : ℕ) : ℤ) = (N : ℤ) - 1 - j.val := by
          have hjN := j.isLt
          omega
        rw [ite_eq_left hp, Int.toNat_of_nonneg hn, hdiff]
        ring
      · have hz : (-k.val j).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
        simp only [ite_eq_right hp, hz, Int.natCast_zero, mul_zero]
    _ = _ := h

/-- Lemma 3.2(3) in signed integer/indicator notation and with a finite bound. -/
theorem integerSpectrum_positive_mass_signed {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, if 0 < k.val j then k.val j else 0) =
      ∑ i ∈ Finset.range (partitionHeight (positiveSpectrumPartition k)),
        (i + 1 : ℤ) * finiteMultiplicity k (i + 1 : ℤ) := by
  have h : (∑ j : Fin N, ((k.val j).toNat : ℤ)) =
      ∑ i ∈ Finset.range (partitionHeight (positiveSpectrumPartition k)),
        (i + 1 : ℤ) * finiteMultiplicity k (i + 1 : ℤ) := by
    exact_mod_cast integerSpectrum_positive_mass_identity k
  calc
    _ = ∑ j : Fin N, ((k.val j).toNat : ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hp : 0 < k.val j
      · rw [ite_eq_left hp, Int.toNat_of_nonneg hp.le]
      · have hz : (k.val j).toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hp)
        simp only [ite_eq_right hp, hz, Int.natCast_zero]
    _ = _ := h

private theorem finiteAntitone_tail_by_multiplicity {N : ℕ} (f : Fin N → ℕ)
    (hf : Antitone f) (i : ℕ) :
    (Finset.univ.filter (fun j : Fin N => i + 1 ≤ f j)).card =
      ∑ m ∈ Finset.Icc (i + 1) (partitionHeight (finiteAntitonePartition f hf)),
        (Finset.univ.filter (fun j : Fin N => f j = m)).card := by
  let S := Finset.univ.filter (fun j : Fin N => i + 1 ≤ f j)
  let H := partitionHeight (finiteAntitonePartition f hf)
  have hmaps : ∀ j ∈ S, f j ∈ Finset.Icc (i + 1) H := by
    intro j hj
    have hlow := (Finset.mem_filter.mp hj).2
    have hb := partition_row_le_height (finiteAntitonePartition f hf) j.val
    rw [finiteAntitonePartition_apply] at hb
    exact Finset.mem_Icc.mpr ⟨hlow, hb⟩
  have hsum := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  calc
    _ = ∑ m ∈ Finset.Icc (i + 1) H, (S.filter (fun j => f j = m)).card := hsum.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      congr 1
      ext j
      have hlow := (Finset.mem_Icc.mp hm).1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      omega

/-- Positive tail counts are literal finite sums of positive multiplicities. -/
theorem integerPositiveColumnLength_eq_sum_multiplicity {N : ℕ}
    (k : IntegerSpectrum N) (i : ℕ) :
    integerPositiveColumnLength k i =
      ∑ m ∈ Finset.Icc (i + 1) (partitionHeight (positiveSpectrumPartition k)),
        finiteMultiplicity k (m : ℤ) := by
  rw [← positiveSpectrumPartition_columnLength, positiveSpectrumPartition,
    finiteAntitonePartition_columnLength]
  apply (finiteAntitone_tail_by_multiplicity
    (fun j => (k.val j).toNat) (integerSpectrum_positive_parts_antitone k) i).trans
  apply Finset.sum_congr rfl
  intro m hm
  have hlow := (Finset.mem_Icc.mp hm).1
  unfold finiteMultiplicity
  congr 1
  apply Finset.filter_congr
  intro j hj
  omega

/-- Negative tail counts are literal finite sums of negative multiplicities. -/
theorem integerNegativeColumnLength_eq_sum_multiplicity {N : ℕ}
    (k : IntegerSpectrum N) (i : ℕ) :
    integerNegativeColumnLength k i =
      ∑ m ∈ Finset.Icc (i + 1) (partitionHeight (negativeSpectrumPartition k)),
        finiteMultiplicity k (-(m : ℤ)) := by
  rw [← negativeSpectrumPartition_columnLength, negativeSpectrumPartition,
    finiteAntitonePartition_columnLength]
  apply (finiteAntitone_tail_by_multiplicity
    (fun j => (-k.val j.rev).toNat) (integerSpectrum_negative_parts_antitone k) i).trans
  apply Finset.sum_congr rfl
  intro m hm
  have hlow := (Finset.mem_Icc.mp hm).1
  unfold finiteMultiplicity
  apply Finset.card_bij (fun j hj => j.rev)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  · intro a ha b hb hab
    exact Fin.rev_injective hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
    omega

/-- Complement form of the positive tail count in Lemma 3.2(1). -/
theorem integerPositiveColumnLength_eq_sub_nonpositive {N : ℕ}
    (k : IntegerSpectrum N) (i : ℕ) :
    integerPositiveColumnLength k i =
      N - (Finset.univ.filter (fun j : Fin N => k.val j ≤ (i : ℤ))).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (fun j => k.val j ≤ (i : ℤ))
  have hfilter : (Finset.univ.filter (fun j : Fin N => ¬ k.val j ≤ (i : ℤ))) =
      Finset.univ.filter (fun j : Fin N => (i + 1 : ℤ) ≤ k.val j) := by
    apply Finset.filter_congr
    intro j hj
    omega
  rw [hfilter, Finset.card_univ, Fintype.card_fin] at h
  unfold integerPositiveColumnLength
  omega

/-- Both finite height cutoffs bound every integer exponent. -/
theorem integerSpectrum_bounds {N : ℕ} (k : IntegerSpectrum N) (j : Fin N) :
    -(partitionHeight (negativeSpectrumPartition k) : ℤ) ≤ k.val j ∧
      k.val j ≤ (partitionHeight (positiveSpectrumPartition k) : ℤ) := by
  have hp := partition_row_le_height (positiveSpectrumPartition k) j.val
  have hn := partition_row_le_height (negativeSpectrumPartition k) j.rev.val
  change (positiveSpectrumPartition k).val j.val ≤ _ at hp
  change (negativeSpectrumPartition k).val j.rev.val ≤ _ at hn
  simp only [positiveSpectrumPartition, finiteAntitonePartition_apply] at hp
  simp only [negativeSpectrumPartition, finiteAntitonePartition_apply, Fin.rev_rev] at hn
  change (k.val j).toNat ≤ partitionHeight (positiveSpectrumPartition k) at hp
  change (-k.val j).toNat ≤ partitionHeight (negativeSpectrumPartition k) at hn
  omega

/-- Multiplicities outside the two explicit finite height bounds vanish. -/
theorem finiteMultiplicity_eq_zero_outside_bounds {N : ℕ} (k : IntegerSpectrum N) (m : ℤ)
    (hm : m < -(partitionHeight (negativeSpectrumPartition k) : ℤ) ∨
      (partitionHeight (positiveSpectrumPartition k) : ℤ) < m) :
    finiteMultiplicity k m = 0 := by
  unfold finiteMultiplicity
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro j hj heq
  have hbound := integerSpectrum_bounds k j
  omega

/-- Finite multiplicity-tail formulation of Lemma 3.2(1). -/
theorem integerSpectrum_positive_weighted_multiplicity {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, if 0 < k.val j then k.val j * (2 * (j.val : ℤ) + 1) else 0) =
      ∑ i ∈ Finset.range (partitionHeight (positiveSpectrumPartition k)),
        ((∑ m ∈ Finset.Icc (i + 1) (partitionHeight (positiveSpectrumPartition k)),
          finiteMultiplicity k (m : ℤ)) : ℤ) ^ 2 := by
  rw [integerSpectrum_positive_weighted_signed]
  simp only [integerPositiveColumnLength_eq_sum_multiplicity, Nat.cast_sum]

/-- Finite multiplicity-tail formulation of Lemma 3.2(2). -/
theorem integerSpectrum_negative_weighted_multiplicity {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, if k.val j ≤ 0 then
      k.val j * (2 * (j.val : ℤ) + 1 - 2 * N) else 0) =
      ∑ i ∈ Finset.range (partitionHeight (negativeSpectrumPartition k)),
        ((∑ m ∈ Finset.Icc (i + 1) (partitionHeight (negativeSpectrumPartition k)),
          finiteMultiplicity k (-(m : ℤ))) : ℤ) ^ 2 := by
  rw [integerSpectrum_negative_weighted_signed]
  simp only [integerNegativeColumnLength_eq_sum_multiplicity, Nat.cast_sum]

/-- The padded positive partition has exactly the total positive spectral mass. -/
theorem positiveSpectrumPartition_size {N : ℕ} (k : IntegerSpectrum N) :
    partitionSize (positiveSpectrumPartition k) = ∑ j : Fin N, (k.val j).toNat := by
  have h := finiteAntitonePartition_sum
    (fun j => (k.val j).toNat) (integerSpectrum_positive_parts_antitone k) (fun _ => 1)
  simpa only [partitionSize, positiveSpectrumPartition, one_mul] using h

/-- The full real exponent in Proposition 3.1 splits into the positive energy,
negative energy and the `s`-weighted positive mass used in Proposition 3.3. -/
theorem integerSpectrum_hua_exponent {N : ℕ} (k : IntegerSpectrum N) (s : ℝ) :
    -(s + 2 * N) * (∑ j : Fin N, max (k.val j : ℝ) 0) -
      (∑ j : Fin N, (2 * (j.val : ℝ) + 1 - 2 * N) * k.val j) =
      -s * (partitionSize (positiveSpectrumPartition k) : ℝ) -
        (columnSquareSum (positiveSpectrumPartition k) : ℝ) -
        (columnSquareSum (negativeSpectrumPartition k) : ℝ) := by
  have hpweight : (∑ j : Fin N, (2 * (j.val : ℝ) + 1) * ((k.val j).toNat : ℝ)) =
      (columnSquareSum (positiveSpectrumPartition k) : ℝ) := by
    have hnat : (∑ j : Fin N, (2 * j.val + 1) * (k.val j).toNat) =
        columnSquareSum (positiveSpectrumPartition k) := by
      simpa only [columnSquareSum, positiveSpectrumPartition_columnLength] using
        integerSpectrum_positive_weighted_identity k
    exact_mod_cast hnat
  have hnweight : (∑ j : Fin N, (2 * ((N - 1 - j.val : ℕ) : ℝ) + 1) *
      ((-k.val j).toNat : ℝ)) = (columnSquareSum (negativeSpectrumPartition k) : ℝ) := by
    have hnat : (∑ j : Fin N, (2 * (N - 1 - j.val) + 1) * (-k.val j).toNat) =
        columnSquareSum (negativeSpectrumPartition k) := by
      simpa only [columnSquareSum, negativeSpectrumPartition_columnLength] using
        integerSpectrum_negative_weighted_identity k
    exact_mod_cast hnat
  have hmass : (∑ j : Fin N, ((k.val j).toNat : ℝ)) =
      (partitionSize (positiveSpectrumPartition k) : ℝ) := by
    exact_mod_cast (positiveSpectrumPartition_size k).symm
  have hpoint (j : Fin N) :
      -(s + 2 * N) * max (k.val j : ℝ) 0 -
        (2 * (j.val : ℝ) + 1 - 2 * N) * k.val j =
      -s * ((k.val j).toNat : ℝ) -
        (2 * (j.val : ℝ) + 1) * ((k.val j).toNat : ℝ) -
        (2 * ((N - 1 - j.val : ℕ) : ℝ) + 1) * ((-k.val j).toNat : ℝ) := by
    by_cases hk : 0 ≤ k.val j
    · have hkR : (0 : ℝ) ≤ k.val j := by exact_mod_cast hk
      have hpc : ((k.val j).toNat : ℝ) = (k.val j : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk
      have hnc : (-k.val j).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      rw [max_eq_left hkR, hpc, hnc]
      push_cast
      ring
    · have hkR : (k.val j : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
      have hpc : (k.val j).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      have hnc : ((-k.val j).toNat : ℝ) = -(k.val j : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k.val j by omega)
      have hdiffI : ((N - 1 - j.val : ℕ) : ℤ) = (N : ℤ) - 1 - j.val := by
        have hjN := j.isLt
        omega
      have hdiff : ((N - 1 - j.val : ℕ) : ℝ) = (N : ℝ) - 1 - j.val := by
        exact_mod_cast hdiffI
      rw [max_eq_right hkR, hpc, hnc, hdiff]
      push_cast
      ring
  calc
    _ = ∑ j : Fin N, (-(s + 2 * N) * max (k.val j : ℝ) 0 -
        (2 * (j.val : ℝ) + 1 - 2 * N) * k.val j) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ j : Fin N, (-s * ((k.val j).toNat : ℝ) -
        (2 * (j.val : ℝ) + 1) * ((k.val j).toNat : ℝ) -
        (2 * ((N - 1 - j.val : ℕ) : ℝ) + 1) * ((-k.val j).toNat : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hpoint j
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hmass, hpweight, hnweight]

end PadicHua
