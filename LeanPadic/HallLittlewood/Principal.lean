module

public import LeanPadic.HallLittlewood.Geometric
public import LeanPadic.HallLittlewood.Normalization

/-! Genuine principal specializations and limits of the finite-variable
Hall–Littlewood symmetrization, for Remark 1.10 of arXiv:2009.04762v2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped BigOperators Classical

namespace PadicHua

private theorem partition_weighted_sum_extend (lam : Partition) (w : ℕ → ℕ)
    (N : ℕ) (hN : partitionLength lam ≤ N) :
    (∑ j ∈ Finset.range N, w j * lam.val j) =
      ∑ j ∈ Finset.range (partitionLength lam), w j * lam.val j := by
  symm
  apply Finset.sum_subset (Finset.range_mono hN)
  intro j hj hjL
  have hle : partitionLength lam ≤ j := by
    simpa only [Finset.mem_range, not_lt] using hjL
  rw [partition_zero_of_length_le lam j hle, mul_zero]

/-- The geometric monomial is determined by partition size and the row statistic. -/
theorem geometric_monomial_product (t c : ℝ) (lam : Partition) (N : ℕ)
    (hN : partitionLength lam ≤ N) :
    (∏ i : Fin N, (c * t ^ i.val) ^ lam.val i.val) =
      c ^ partitionSize lam * t ^ (∑ j ∈ Finset.range (partitionLength lam), j * lam.val j) := by
  simp_rw [mul_pow, ← pow_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hmass : (∑ i : Fin N, lam.val i.val) = partitionSize lam := by
    rw [Fin.sum_univ_eq_sum_range (fun j => lam.val j)]
    simpa only [one_mul, partitionSize] using
      partition_weighted_sum_extend lam (fun _ => 1) N hN
  have hstat : (∑ i : Fin N, i.val * lam.val i.val) =
      ∑ j ∈ Finset.range (partitionLength lam), j * lam.val j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j * lam.val j)]
    exact partition_weighted_sum_extend lam id N hN
  rw [hmass, hstat]

/-- The positive-multiplicity Hall–Littlewood factor is strictly positive. -/
theorem hallLittlewoodB_pos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (lam : Partition) :
    0 < hallLittlewoodB t lam :=
  Finset.prod_pos (fun _i _hi => qPochhammer_pos ht.le ht1 ht.le ht1 _)

/-- Exact principal specialization of the finite symmetrization. -/
theorem hallLittlewoodP_geometric {t c : ℝ} (ht : 0 < t) (ht1 : t < 1) (hc : c ≠ 0)
    (lam : Partition) (N : ℕ) (hN : partitionLength lam ≤ N) :
    hallLittlewoodP t lam N (fun i => c * t ^ i.val) =
      c ^ partitionSize lam * t ^ (∑ j ∈ Finset.range (partitionLength lam), j * lam.val j) *
        qPochhammer t t N /
          (qPochhammer t t (N - partitionLength lam) * hallLittlewoodB t lam) := by
  rw [hallLittlewoodP_geometric_single_term t c lam N hN,
    geometric_interaction_product ht ht1 hc, geometric_monomial_product t c lam N hN,
    hallLittlewoodV_eq t lam N hN]
  field_simp [pow_ne_zero N (ne_of_gt (sub_pos.mpr ht1))]

/-- The actual finite P-polynomials converge at every positive geometric alphabet. -/
theorem tendsto_hallLittlewoodP_geometric {t c : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hc : c ≠ 0) (lam : Partition) :
    Tendsto (fun N : ℕ => hallLittlewoodP t lam N (fun i => c * t ^ i.val)) atTop
      (𝓝 (c ^ partitionSize lam *
        t ^ (∑ j ∈ Finset.range (partitionLength lam), j * lam.val j) / hallLittlewoodB t lam)) := by
  let C := c ^ partitionSize lam *
    t ^ (∑ j ∈ Finset.range (partitionLength lam), j * lam.val j)
  have hQ := qPochhammer_tendsto ht.le ht1 ht.le ht1
  have hQinf : qPochhammerInf t t ≠ 0 := ne_of_gt (qPochhammerInf_pos ht.le ht1 ht.le ht1)
  have hB : hallLittlewoodB t lam ≠ 0 := ne_of_gt (hallLittlewoodB_pos ht ht1 lam)
  have hlim : Tendsto (fun N : ℕ => C * qPochhammer t t N /
      (qPochhammer t t (N - partitionLength lam) * hallLittlewoodB t lam)) atTop
      (𝓝 (C * qPochhammerInf t t / (qPochhammerInf t t * hallLittlewoodB t lam))) :=
    (tendsto_const_nhds.mul hQ).div
      ((hQ.comp (tendsto_sub_atTop_nat (partitionLength lam))).mul tendsto_const_nhds)
      (mul_ne_zero hQinf hB)
  have hvalue : C * qPochhammerInf t t / (qPochhammerInf t t * hallLittlewoodB t lam) =
      C / hallLittlewoodB t lam := by field_simp
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (partitionLength lam)] with N hN
  exact (hallLittlewoodP_geometric ht ht1 hc lam N hN).symm

/-- The actual finite Q-polynomials converge, cancelling their genuine b-factor. -/
theorem tendsto_hallLittlewoodQ_geometric {t c : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hc : c ≠ 0) (lam : Partition) :
    Tendsto (fun N : ℕ => hallLittlewoodQ t lam N (fun i => c * t ^ i.val)) atTop
      (𝓝 (c ^ partitionSize lam *
        t ^ (∑ j ∈ Finset.range (partitionLength lam), j * lam.val j))) := by
  have hB : hallLittlewoodB t lam ≠ 0 := ne_of_gt (hallLittlewoodB_pos ht ht1 lam)
  have hlim : Tendsto (fun N : ℕ => hallLittlewoodB t lam *
      hallLittlewoodP t lam N (fun i => c * t ^ i.val)) atTop
      (𝓝 (hallLittlewoodB t lam * (c ^ partitionSize lam *
        t ^ (∑ j ∈ Finset.range (partitionLength lam), j * lam.val j) / hallLittlewoodB t lam))) :=
    tendsto_const_nhds.mul (tendsto_hallLittlewoodP_geometric ht ht1 hc lam)
  have hvalue : hallLittlewoodB t lam * (c ^ partitionSize lam *
      t ^ (∑ j ∈ Finset.range (partitionLength lam), j * lam.val j) / hallLittlewoodB t lam) =
      c ^ partitionSize lam * t ^ (∑ j ∈ Finset.range (partitionLength lam), j * lam.val j) := by
    field_simp
  rw [hvalue] at hlim
  exact hlim

private theorem hallLittlewood_geometric_energy (p : ℕ) [Fact p.Prime] (s : ℝ)
    (lam : Partition) :
    (((p : ℝ) ^ (-s) * q p) ^ partitionSize lam *
      q p ^ (∑ j ∈ Finset.range (partitionLength lam), j * lam.val j)) *
      q p ^ (∑ j ∈ Finset.range (partitionLength lam), j * lam.val j) =
      (p : ℝ) ^ (-(columnSquareSum lam : ℝ) - s * partitionSize lam) := by
  let n := ∑ j ∈ Finset.range (partitionLength lam), j * lam.val j
  have hCSS : columnSquareSum lam = partitionSize lam + 2 * n :=
    columnSquareSum_eq_size_add_twice lam
  have hpow : q p ^ partitionSize lam * q p ^ n * q p ^ n = q p ^ columnSquareSum lam := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hq : q p = (p : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    rfl
  have hp : (0 : ℝ) < p := lt_trans zero_lt_one (prime_real_one_lt p)
  change (((p : ℝ) ^ (-s) * q p) ^ partitionSize lam * q p ^ n) * q p ^ n = _
  calc
    _ = ((p : ℝ) ^ (-s)) ^ partitionSize lam *
        (q p ^ partitionSize lam * q p ^ n * q p ^ n) := by
      rw [mul_pow]
      ring
    _ = ((p : ℝ) ^ (-s)) ^ partitionSize lam * q p ^ columnSquareSum lam := by rw [hpow]
    _ = _ := by
      rw [hq, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
        ← Real.rpow_add hp]
      congr 1
      ring

/-- Remark 1.10: the actual finite-variable P/Q symmetrizations have
the stated geometric-alphabet limits, and their product is exactly equation (8).
The proof works for every real `s`; in particular it includes the full source
probability range `s > -1`, including `p^(-s) ≥ 1`. -/
theorem hallLittlewood_identification (p : ℕ) [Fact p.Prime] (s : ℝ) (lam : Partition) :
    ∃ P Q : ℝ,
      Tendsto (fun N : ℕ => hallLittlewoodP (q p) lam N
        (fun i => (p : ℝ) ^ (-s) * q p ^ (i.val + 1))) atTop (𝓝 P) ∧
      Tendsto (fun N : ℕ => hallLittlewoodQ (q p) lam N
        (fun i => q p ^ i.val)) atTop (𝓝 Q) ∧
      partitionWeight p s lam = qPochhammerInf (a p s) (q p) * P * Q := by
  let n := ∑ j ∈ Finset.range (partitionLength lam), j * lam.val j
  let c := (p : ℝ) ^ (-s) * q p
  let P := c ^ partitionSize lam * q p ^ n / hallLittlewoodB (q p) lam
  let Q := q p ^ n
  have hc : c ≠ 0 := ne_of_gt (mul_pos
    (Real.rpow_pos_of_pos (lt_trans zero_lt_one (prime_real_one_lt p)) _) (q_pos p))
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · have hlim := tendsto_hallLittlewoodP_geometric (q_pos p) (q_lt_one p) hc lam
    change Tendsto (fun N : ℕ => hallLittlewoodP (q p) lam N
      (fun i => (p : ℝ) ^ (-s) * q p ^ (i.val + 1))) atTop
      (𝓝 (c ^ partitionSize lam * q p ^ n / hallLittlewoodB (q p) lam))
    convert hlim using 1
    funext N
    congr 1
    funext i
    dsimp only [c]
    rw [pow_succ']
    ring
  · have hlim := tendsto_hallLittlewoodQ_geometric (q_pos p) (q_lt_one p)
      (show (1 : ℝ) ≠ 0 by norm_num) lam
    simpa only [one_mul, one_pow] using hlim
  · have henergy := hallLittlewood_geometric_energy p s lam
    change qPochhammerInf (a p s) (q p) *
      (p : ℝ) ^ (-(columnSquareSum lam : ℝ) - s * partitionSize lam) /
        hallLittlewoodB (q p) lam = qPochhammerInf (a p s) (q p) *
          (c ^ partitionSize lam * q p ^ n / hallLittlewoodB (q p) lam) * q p ^ n
    rw [← henergy]
    dsimp only [c, n]
    ring

end PadicHua
