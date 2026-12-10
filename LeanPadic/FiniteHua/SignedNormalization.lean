module

public import LeanPadic.FiniteHua.PartitionSums
public import LeanPadic.FiniteHua.SignedWeight

/-! Normalization in the actual positive and negative padded partition coordinates.
The argument uses fixed-length partition masses, a stochastic finite row, and
the independent terminating q-Chu–Vandermonde identity. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical ENNReal

namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The exact finite spectral weight in signed partition coordinates. -/
def signedPartitionCoreWeight (s : ℝ) (N : ℕ) (lam mu : Partition) : ℝ :=
  (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
    (partitionCore p s lam * partitionCore p 0 mu) /
    qPochhammer (q p) (q p) (N - (partitionLength lam + partitionLength mu))

theorem signedPartitionCoreWeight_pos {s : ℝ} (hs : -1 < s) (N : ℕ)
    (lam mu : Partition) : 0 < signedPartitionCoreWeight p s N lam mu := by
  exact div_pos (mul_pos (mul_pos (huaConstant_pos p hs N)
    (sq_pos_of_pos (q_pochhammer_pos p N)))
    (mul_pos (partitionCore_pos p s lam) (partitionCore_pos p 0 mu)))
    (q_pochhammer_pos p _)

/-- The positive partition marginal after summing over all negative partitions. -/
theorem partitionCore_hua_bounded_tsum {s : ℝ} (hs : -1 < s) (N : ℕ) :
    (∑' lam : Partition,
      (if partitionLength lam ≤ N then
        ENNReal.ofReal ((huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) /
          qPochhammer (q p) (q p) (N - partitionLength lam) ^ 2)
      else 0) * ENNReal.ofReal (partitionCore p s lam)) = 1 := by
  let C := huaConstant p s N * qPochhammer (q p) (q p) N ^ 2
  have hC : 0 ≤ C := mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _)
  rw [partitionCore_length_weighted_tsum p hs (fun x =>
    if x ≤ N then ENNReal.ofReal (C / qPochhammer (q p) (q p) (N - x) ^ 2) else 0)]
  rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun x hx => by
    have hnx : ¬x ≤ N := by
      have hbound : ¬x < N + 1 := by simpa only [Finset.mem_range] using hx
      omega
    simp only [hnx, reduceIte, zero_mul])]
  have hterm (x : ℕ) (hx : x ∈ Finset.range (N + 1)) :
      (if x ≤ N then ENNReal.ofReal (C / qPochhammer (q p) (q p) (N - x) ^ 2) else 0) *
        ENNReal.ofReal ((p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) /
          (qPochhammer (q p) (q p) x * qPochhammer (a p s) (q p) x)) =
      ENNReal.ofReal (C * ((p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) /
        (qPochhammer (q p) (q p) x * qPochhammer (q p) (q p) (N - x) ^ 2 *
          qPochhammer (a p s) (q p) x))) := by
    rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hx)),
      ← ENNReal.ofReal_mul (div_nonneg hC (sq_nonneg _))]
    congr 1
    ring
  calc
    _ = ∑ x ∈ Finset.range (N + 1),
        ENNReal.ofReal (C * ((p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) /
          (qPochhammer (q p) (q p) x * qPochhammer (q p) (q p) (N - x) ^ 2 *
            qPochhammer (a p s) (q p) x))) := Finset.sum_congr rfl hterm
    _ = ENNReal.ofReal (∑ x ∈ Finset.range (N + 1),
        C * ((p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) /
          (qPochhammer (q p) (q p) x * qPochhammer (q p) (q p) (N - x) ^ 2 *
            qPochhammer (a p s) (q p) x))) := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro x hx
      exact mul_nonneg hC (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        (mul_nonneg (mul_nonneg (q_pochhammer_pos p x).le (sq_nonneg _))
          (a_pochhammer_pos p hs x).le))
    _ = 1 := by rw [finiteInitialWeight_sum p hs N, ENNReal.ofReal_one]

/-- Sum the negative partition coordinate, retaining its exact zero multiplicity. -/
theorem signedPartitionCoreWeight_inner_tsum {s : ℝ} (hs : -1 < s) (N : ℕ)
    (lam : Partition) :
    (∑' mu : Partition, if partitionLength lam + partitionLength mu ≤ N then
      ENNReal.ofReal (signedPartitionCoreWeight p s N lam mu) else 0) =
      (if partitionLength lam ≤ N then
        ENNReal.ofReal ((huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) /
          qPochhammer (q p) (q p) (N - partitionLength lam) ^ 2)
      else 0) * ENNReal.ofReal (partitionCore p s lam) := by
  let C := huaConstant p s N * qPochhammer (q p) (q p) N ^ 2
  have hC : 0 ≤ C := mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _)
  by_cases hL : partitionLength lam ≤ N
  · rw [ite_eq_left hL]
    have hterm (mu : Partition) :
        (if partitionLength lam + partitionLength mu ≤ N then
          ENNReal.ofReal (signedPartitionCoreWeight p s N lam mu) else 0) =
        ENNReal.ofReal (C * partitionCore p s lam) *
          ((if partitionLength mu ≤ N - partitionLength lam then
            ENNReal.ofReal ((qPochhammer (q p) (q p)
              (N - partitionLength lam - partitionLength mu))⁻¹) else 0) *
            ENNReal.ofReal (partitionCore p 0 mu)) := by
      by_cases hmu : partitionLength mu ≤ N - partitionLength lam
      · have hsum : partitionLength lam + partitionLength mu ≤ N := by omega
        rw [ite_eq_left hsum, ite_eq_left hmu,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (q_pochhammer_pos p _).le),
          ← ENNReal.ofReal_mul (mul_nonneg hC (partitionCore_pos p s lam).le)]
        congr 1
        unfold signedPartitionCoreWeight
        change C * (partitionCore p s lam * partitionCore p 0 mu) /
          qPochhammer (q p) (q p) (N - (partitionLength lam + partitionLength mu)) = _
        rw [Nat.sub_sub]
        ring
      · have hsum : ¬partitionLength lam + partitionLength mu ≤ N := by omega
        simp only [hsum, hmu, reduceIte, zero_mul, mul_zero]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, partitionCore_bounded_tsum p (by norm_num : (-1 : ℝ) < 0),
      a_zero_eq_q]
    rw [← ENNReal.ofReal_mul (mul_nonneg hC (partitionCore_pos p s lam).le),
      ← ENNReal.ofReal_mul (div_nonneg hC (sq_nonneg _))]
    congr 1
    ring
  · have hterm (mu : Partition) :
        ¬partitionLength lam + partitionLength mu ≤ N := by omega
    simp only [hL, hterm, reduceIte, tsum_zero, zero_mul]

/-- The unrescaled finite weights have total mass one in signed partition coordinates. -/
theorem signedPartitionCoreWeight_tsum {s : ℝ} (hs : -1 < s) (N : ℕ) :
    (∑' lam : SignedPartitionPair N,
      ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2)) = 1 := by
  rw [show (∑' lam : SignedPartitionPair N,
      ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2)) =
    ∑' lam : Partition × Partition,
      if partitionLength lam.1 + partitionLength lam.2 ≤ N then
        ENNReal.ofReal (signedPartitionCoreWeight p s N lam.1 lam.2) else 0 by
    let S : Set (Partition × Partition) :=
      {lam | partitionLength lam.1 + partitionLength lam.2 ≤ N}
    let e : SignedPartitionPair N ≃ S :=
      { toFun := fun lam => ⟨lam.val, by exact lam.property⟩
        invFun := fun lam => ⟨lam.val, by exact lam.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      _ = ∑' lam : S,
          ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) :=
        e.tsum_eq _
      _ = _ := by
        rw [tsum_subtype S (fun lam =>
          ENNReal.ofReal (signedPartitionCoreWeight p s N lam.1 lam.2))]
        apply tsum_congr
        intro lam
        simp only [S, Set.indicator_apply, Set.mem_ofPred_eq]]
  rw [ENNReal.tsum_prod']
  simp_rw [signedPartitionCoreWeight_inner_tsum p hs N]
  exact partitionCore_hua_bounded_tsum p hs N

/-- Exact finite Hua spectral normalization in every dimension, independently
of any finite Hua probability premise. -/
theorem finiteSingularWeight_tsum_ofReal {s : ℝ} (hs : -1 < s) (N : ℕ) :
    (∑' k : IntegerSpectrum N, ENNReal.ofReal (finiteSingularWeight p s N k)) = 1 := by
  rw [finiteSingularWeight_tsum_signedCore p s N]
  exact signedPartitionCoreWeight_tsum p hs N

end PadicHua
