module

public import LeanPadic.Markov.PartitionLaw
public import LeanPadic.Partition.NegativePath
public import LeanPadic.FiniteHua.Normalization

/-! Exact finite-length partition sums for the finite Hua normalization.
These follow from the already constructed infinite partition probability law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PadicHua

/-- The first column contains every strictly positive padded row. -/
theorem columnLength_zero_eq_length (lam : Partition) :
    columnLength lam 0 = partitionLength lam := by
  unfold columnLength
  rw [Finset.filter_eq_self.mpr]
  · exact Finset.card_range _
  · intro j hj
    have hjL := Finset.mem_range.mp hj
    have hp : lam.val j ≠ 0 := by
      intro hz
      have hle : partitionLength lam ≤ j := by
        apply Nat.find_min'
        intro i hi
        exact Nat.eq_zero_of_le_zero ((lam.property.1 hi).trans_eq hz)
      omega
    omega

variable (p : ℕ) [Fact p.Prime]

/-- The partition weight with its common infinite-product constant removed. -/
def partitionCore (s : ℝ) (lam : Partition) : ℝ :=
  (p : ℝ) ^ (-(columnSquareSum lam : ℝ) - s * partitionSize lam) /
    ∏ i ∈ Finset.range (partitionHeight lam),
      qPochhammer (q p) (q p) (multiplicity lam (i + 1))

theorem partitionCore_pos (s : ℝ) (lam : Partition) : 0 < partitionCore p s lam := by
  apply div_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one (prime_real_one_lt p)) _)
  exact Finset.prod_pos (fun _ _ => q_pochhammer_pos p _)

omit [Fact p.Prime] in
theorem partitionWeight_eq_core_mul (s : ℝ) (lam : Partition) :
    partitionWeight p s lam = partitionCore p s lam * qPochhammerInf (a p s) (q p) := by
  unfold partitionCore partitionWeight
  ring

/-- The mass at one prescribed partition length in the infinite partition law. -/
theorem partitionWeight_length_tsum {s : ℝ} (hs : -1 < s) (x : ℕ) :
    (∑' lam : partitionLength ⁻¹' {x},
      ENNReal.ofReal (partitionWeight p s lam.val)) = ENNReal.ofReal (initialWeight p s x) := by
  let : Countable Partition := partition_countable
  have hset : {lam : Partition | ∀ i : Fin (0 + 1), columnLength lam i.val = x} =
      {lam | partitionLength lam = x} := by
    ext lam
    change (∀ i : Fin (0 + 1), columnLength lam i.val = x) ↔ partitionLength lam = x
    constructor
    · intro h
      simpa only [Fin.val_zero, columnLength_zero_eq_length] using h 0
    · intro h i
      have hi : i.val = 0 := by have := i.isLt; omega
      simpa only [hi, columnLength_zero_eq_length] using h
  have h := partitionLaw_cylinder p hs 0 (fun _ => x)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  rw [hset, partitionLaw, Measure.sum_apply _ ((Set.to_countable _).measurableSet)] at h
  rw [tsum_subtype (partitionLength ⁻¹' {x})
    (fun lam => ENNReal.ofReal (partitionWeight p s lam))]
  rw [← h]
  apply tsum_congr
  intro lam
  by_cases hmem : partitionLength lam = x
  · simp [Measure.smul_apply, hmem]
  · simp [Measure.smul_apply, hmem]

/-- Removing the common positive constant yields an exact core sum at each length. -/
theorem partitionCore_length_tsum {s : ℝ} (hs : -1 < s) (x : ℕ) :
    (∑' lam : partitionLength ⁻¹' {x},
      ENNReal.ofReal (partitionCore p s lam.val)) =
      ENNReal.ofReal ((p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) /
        (qPochhammer (q p) (q p) x * qPochhammer (a p s) (q p) x)) := by
  have hA : 0 < qPochhammerInf (a p s) (q p) := (hua_pochhammer_converges_positive p hs).2
  apply (ENNReal.mul_left_inj (ENNReal.ofReal_ne_zero_iff.mpr hA) ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.tsum_mul_right]
  calc
    _ = ∑' lam : partitionLength ⁻¹' {x},
        ENNReal.ofReal (partitionWeight p s lam.val) := by
      apply tsum_congr
      intro lam
      rw [← ENNReal.ofReal_mul (partitionCore_pos p s lam.val).le,
        ← partitionWeight_eq_core_mul]
    _ = ENNReal.ofReal (initialWeight p s x) := partitionWeight_length_tsum p hs x
    _ = _ := by
      rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        (mul_nonneg (q_pochhammer_pos p x).le (a_pochhammer_pos p hs x).le))]
      congr 1
      unfold initialWeight
      ring

/-- Group an arbitrary nonnegative length factor against the exact core masses. -/
theorem partitionCore_length_weighted_tsum {s : ℝ} (hs : -1 < s) (f : ℕ → ℝ≥0∞) :
    (∑' lam : Partition, f (partitionLength lam) * ENNReal.ofReal (partitionCore p s lam)) =
      ∑' x : ℕ, f x * ENNReal.ofReal ((p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) /
        (qPochhammer (q p) (q p) x * qPochhammer (a p s) (q p) x)) := by
  rw [← ENNReal.tsum_fiberwise
    (fun lam : Partition => f (partitionLength lam) * ENNReal.ofReal (partitionCore p s lam))
    partitionLength]
  apply tsum_congr
  intro x
  rw [← partitionCore_length_tsum p hs x, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro lam
  have hx : partitionLength lam.val = x := lam.property
  rw [hx]

/-- Summing over all partitions with at most `n` rows gives one stochastic row.
The missing zero multiplicity is exactly the extra finite q-factorial. -/
theorem partitionCore_bounded_tsum {s : ℝ} (hs : -1 < s) (n : ℕ) :
    (∑' lam : Partition,
      (if partitionLength lam ≤ n then
        ENNReal.ofReal ((qPochhammer (q p) (q p) (n - partitionLength lam))⁻¹)
      else 0) * ENNReal.ofReal (partitionCore p s lam)) =
      ENNReal.ofReal ((qPochhammer (q p) (q p) n *
        qPochhammer (a p s) (q p) n)⁻¹) := by
  rw [partitionCore_length_weighted_tsum p hs (fun x =>
    if x ≤ n then ENNReal.ofReal ((qPochhammer (q p) (q p) (n - x))⁻¹) else 0)]
  have hQ (j : ℕ) : qPochhammer (q p) (q p) j ≠ 0 := ne_of_gt (q_pochhammer_pos p j)
  have hA (j : ℕ) : qPochhammer (a p s) (q p) j ≠ 0 := ne_of_gt (a_pochhammer_pos p hs j)
  have hterm (x : ℕ) :
      (if x ≤ n then ENNReal.ofReal ((qPochhammer (q p) (q p) (n - x))⁻¹) else 0) *
        ENNReal.ofReal ((p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) /
          (qPochhammer (q p) (q p) x * qPochhammer (a p s) (q p) x)) =
      ENNReal.ofReal (transitionWeight p s n x) *
        ENNReal.ofReal ((qPochhammer (q p) (q p) n *
          qPochhammer (a p s) (q p) n)⁻¹) := by
    by_cases hx : x ≤ n
    · rw [ite_eq_left hx,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (q_pochhammer_pos p (n - x)).le),
        ← ENNReal.ofReal_mul (transitionWeight_nonneg p hs n x)]
      congr 1
      simp only [transitionWeight, hx, reduceIte]
      field_simp [hQ, hA]
    · simp only [hx, reduceIte, zero_mul, transitionWeight, ENNReal.ofReal_zero]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
    (transitionWeight_nonneg p hs n) (transitionWeight_summable p s n),
    transitionWeight_tsum p hs n, ENNReal.ofReal_one, one_mul]

end PadicHua
