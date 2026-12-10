module

public import LeanPadic.Partition.MarkovPath
public import LeanPadic.Partition.FiniteSpectrum

/-! Corrected negative-chain prefactor in Theorem 3.4 of arXiv:2009.04762v2,
printed page 13. This finite path identity incorporates the source
correction and makes no assertion about a probability law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace PadicHua

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
/-- The source's `s=0` parameter is exactly the common q-base. -/
@[simp] theorem a_zero_eq_q : a p 0 = q p := by
  simp only [a, sub_zero, Real.rpow_neg_one]
  rfl

/-- The corrected finite negative-chain path product. The exponent includes
`b₀²`, and its prefactor contains the square of the initial q-factorial. -/
theorem negative_markov_path_product (lam : Partition) :
    (∏ i ∈ Finset.range (partitionHeight lam),
      transitionWeight p 0 (columnLength lam i) (columnLength lam (i + 1))) =
      (p : ℝ) ^ ((columnLength lam 0 : ℝ) ^ 2 - columnSquareSum lam) *
        qPochhammer (q p) (q p) (columnLength lam 0) ^ 2 /
        (∏ i ∈ Finset.range (partitionHeight lam),
          qPochhammer (q p) (q p) (multiplicity lam (i + 1))) := by
  have hs : (-1 : ℝ) < 0 := by norm_num
  have hinit : initialWeight p 0 (columnLength lam 0) ≠ 0 :=
    ne_of_gt (initialWeight_pos p hs _)
  have hp : (0 : ℝ) < p := lt_trans zero_lt_one (prime_real_one_lt p)
  have henergy : (p : ℝ) ^ (-(columnLength lam 0 : ℝ) ^ 2) *
      (p : ℝ) ^ ((columnLength lam 0 : ℝ) ^ 2 - columnSquareSum lam) =
      (p : ℝ) ^ (-(columnSquareSum lam : ℝ)) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  apply mul_left_cancel₀ hinit
  rw [markov_path_weight_eq_partitionWeight p hs]
  unfold initialWeight partitionWeight
  simp only [a_zero_eq_q, zero_mul, sub_zero]
  have hQ : qPochhammer (q p) (q p) (columnLength lam 0) ≠ 0 :=
    ne_of_gt (q_pochhammer_pos p _)
  calc
    _ = qPochhammerInf (q p) (q p) *
        ((p : ℝ) ^ (-(columnLength lam 0 : ℝ) ^ 2) *
          (p : ℝ) ^ ((columnLength lam 0 : ℝ) ^ 2 - columnSquareSum lam)) /
        (∏ i ∈ Finset.range (partitionHeight lam),
          qPochhammer (q p) (q p) (multiplicity lam (i + 1))) := by rw [henergy]
    _ = _ := by field_simp

/-- Negative integer-tail differences are the corresponding ordinary multiplicities. -/
theorem integerNegativeColumnLength_eq_multiplicity_add_next {N : ℕ}
    (k : IntegerSpectrum N) (i : ℕ) :
    integerNegativeColumnLength k i = finiteMultiplicity k (-(i + 1 : ℤ)) +
      integerNegativeColumnLength k (i + 1) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun j : Fin N => k.val j ≤ -(i + 1 : ℤ)))
    (fun j => k.val j = -(i + 1 : ℤ))
  have hleft : (Finset.univ.filter (fun j : Fin N => k.val j ≤ -(i + 1 : ℤ))).filter
      (fun j => k.val j = -(i + 1 : ℤ)) =
      Finset.univ.filter (fun j : Fin N => k.val j = -(i + 1 : ℤ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hright : (Finset.univ.filter (fun j : Fin N => k.val j ≤ -(i + 1 : ℤ))).filter
      (fun j => ¬ k.val j = -(i + 1 : ℤ)) =
      Finset.univ.filter (fun j : Fin N => k.val j ≤ -(i + 1 + 1 : ℤ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hleft, hright] at h
  exact h.symm

/-- Ordinary negative multiplicities agree with the explicit reversed partition. -/
theorem negativeSpectrumPartition_multiplicity {N : ℕ} (k : IntegerSpectrum N) (i : ℕ) :
    multiplicity (negativeSpectrumPartition k) (i + 1) = finiteMultiplicity k (-(i + 1 : ℤ)) := by
  rw [multiplicity_eq_columnLength_sub, negativeSpectrumPartition_columnLength,
    negativeSpectrumPartition_columnLength, integerNegativeColumnLength_eq_multiplicity_add_next]
  omega

/-- The corrected prefactor expressed directly in a finite signed integer spectrum. -/
theorem integerSpectrum_negative_path_product {N : ℕ} (k : IntegerSpectrum N) :
    (∏ i ∈ Finset.range (partitionHeight (negativeSpectrumPartition k)),
      transitionWeight p 0 (integerNegativeColumnLength k i) (integerNegativeColumnLength k (i + 1))) =
      (p : ℝ) ^ ((integerNegativeColumnLength k 0 : ℝ) ^ 2 -
        (∑ i ∈ Finset.range (partitionHeight (negativeSpectrumPartition k)),
          (integerNegativeColumnLength k i : ℝ) ^ 2)) *
        qPochhammer (q p) (q p) (integerNegativeColumnLength k 0) ^ 2 /
        (∏ i ∈ Finset.range (partitionHeight (negativeSpectrumPartition k)),
          qPochhammer (q p) (q p) (finiteMultiplicity k (-(i + 1 : ℤ)))) := by
  have h := negative_markov_path_product p (negativeSpectrumPartition k)
  simpa only [columnSquareSum, Nat.cast_sum, Nat.cast_pow,
    negativeSpectrumPartition_columnLength, negativeSpectrumPartition_multiplicity] using h

end PadicHua
