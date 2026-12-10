module

public import LeanPadic.QSeries

/-! Finite q-binomial identities for the stochastic normalization in
Definition 1.7 of arXiv:2009.04762v2. -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical

namespace PadicHua

/-- Finite Gaussian binomial in factorial form, zero outside its natural range. -/
def qChoose (q : ℝ) (n j : ℕ) : ℝ :=
  if j ≤ n then qPochhammer q q n /
    (qPochhammer q q j * qPochhammer q q (n - j)) else 0

theorem qChoose_eq_zero {q : ℝ} {n j : ℕ} (h : n < j) : qChoose q n j = 0 := by
  simp [qChoose, Nat.not_le.mpr h]

theorem qChoose_zero {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qChoose q n 0 = 1 := by
  have hn := ne_of_gt (qPochhammer_pos hq.le hq1 hq.le hq1 n)
  simp [qChoose, hn]

theorem qChoose_self {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qChoose q n n = 1 := by
  have hn := ne_of_gt (qPochhammer_pos hq.le hq1 hq.le hq1 n)
  simp [qChoose, hn]

theorem qChoose_pascal {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (n j : ℕ) (hj : j ≤ n) :
    qChoose q (n + 1) (j + 1) =
      qChoose q n (j + 1) + q ^ (n - j) * qChoose q n j := by
  by_cases heq : j = n
  · subst j
    simp [qChoose_self hq hq1, qChoose_eq_zero (Nat.lt_succ_self n)]
  have hjlt : j < n := lt_of_le_of_ne hj heq
  have hp (k : ℕ) : qPochhammer q q k ≠ 0 :=
    ne_of_gt (qPochhammer_pos hq.le hq1 hq.le hq1 k)
  have hf (k : ℕ) : 1 - q * q ^ k ≠ 0 :=
    ne_of_gt (qPochhammer_factor_pos hq.le hq1 hq.le hq1 k)
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  have hpow : q ^ (n - j) * q ^ (j + 1) = q ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [qChoose, show j + 1 ≤ n + 1 by omega, show j + 1 ≤ n by omega,
    hj, reduceIte, Nat.add_sub_add_right]
  rw [qPochhammer_succ, qPochhammer_succ q q j]
  rw [show qPochhammer q q (n - j) =
    qPochhammer q q (n - (j + 1)) * (1 - q ^ (n - j)) by
      rw [hsub, qPochhammer_succ, ← pow_succ']]
  rw [pow_succ' q j] at hpow
  rw [pow_succ' q n] at hpow
  rw [← hpow]
  have hfj : 1 - q * q ^ j ≠ 0 := hf j
  have hfn : 1 - q ^ (n - j) ≠ 0 := by
    rw [hsub, pow_succ']
    exact hf (n - (j + 1))
  field_simp [hp, hfj, hfn]
  ring

theorem qPochhammer_start (a q : ℝ) (n : ℕ) :
    qPochhammer a q (n + 1) = (1 - a) * qPochhammer (a * q) q n := by
  unfold qPochhammer
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_succ']
  ring

/-- The finite stochastic weight in parameters q=1/p and u=p^(-s). -/
def qTransition (q u : ℝ) (n j : ℕ) : ℝ :=
  (q ^ (j * j) * u ^ j) * qChoose q n j *
    (qPochhammer (u * q) q n / qPochhammer (u * q) q j)

theorem qTransition_eq_zero {q u : ℝ} {n j : ℕ} (hj : n < j) :
    qTransition q u n j = 0 := by
  simp [qTransition, qChoose_eq_zero hj]

theorem qTransition_zero {q u : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qTransition q u n 0 = qPochhammer (u * q) q n := by
  simp [qTransition, qChoose_zero hq hq1]

private theorem qTransition_energy {q u : ℝ} (n j : ℕ) (hj : j ≤ n) :
    (q ^ ((j + 1) * (j + 1)) * u ^ (j + 1)) * q ^ (n - j) =
      (u * q ^ (n + 1)) * (q ^ (j * j) * (u * q) ^ j) := by
  have hp : q ^ ((j + 1) * (j + 1)) * q ^ (n - j) =
      q ^ (n + 1) * q ^ (j * j) * q ^ j := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    nlinarith [Nat.sub_add_cancel hj]
  rw [pow_succ u j, mul_pow]
  calc
    _ = (q ^ ((j + 1) * (j + 1)) * q ^ (n - j)) * (u ^ j * u) := by ring
    _ = (q ^ (n + 1) * q ^ (j * j) * q ^ j) * (u ^ j * u) := by rw [hp]
    _ = _ := by ring

theorem qTransition_recurrence {q u : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hu : 0 ≤ u) (huq : u * q < 1) (n j : ℕ) (hj : j ≤ n) :
    qTransition q u (n + 1) (j + 1) =
      (1 - u * q ^ (n + 1)) * qTransition q u n (j + 1) +
      (u * q ^ (n + 1)) * qTransition q (u * q) n j := by
  have haneq : 1 - u * q ≠ 0 := ne_of_gt (sub_pos.mpr huq)
  have haq : 0 ≤ u * q := mul_nonneg hu hq.le
  have hashift : (u * q) * q < 1 :=
    (mul_le_of_le_one_right haq hq1.le).trans_lt huq
  have hden : qPochhammer ((u * q) * q) q j ≠ 0 :=
    ne_of_gt (qPochhammer_pos (mul_nonneg haq hq.le) hashift hq.le hq1 j)
  have hratio_start :
      qPochhammer (u * q) q (n + 1) / qPochhammer (u * q) q (j + 1) =
        qPochhammer ((u * q) * q) q n / qPochhammer ((u * q) * q) q j := by
    rw [qPochhammer_start, qPochhammer_start]
    field_simp [haneq, hden]
  have hratio_end :
      qPochhammer (u * q) q (n + 1) / qPochhammer (u * q) q (j + 1) =
        (1 - u * q ^ (n + 1)) *
          (qPochhammer (u * q) q n / qPochhammer (u * q) q (j + 1)) := by
    rw [qPochhammer_succ, pow_succ']
    ring
  unfold qTransition
  rw [qChoose_pascal hq hq1 n j hj]
  calc
    _ = (q ^ ((j + 1) * (j + 1)) * u ^ (j + 1)) * qChoose q n (j + 1) *
          (qPochhammer (u * q) q (n + 1) / qPochhammer (u * q) q (j + 1)) +
        ((q ^ ((j + 1) * (j + 1)) * u ^ (j + 1)) * q ^ (n - j)) * qChoose q n j *
          (qPochhammer (u * q) q (n + 1) / qPochhammer (u * q) q (j + 1)) := by ring
    _ = _ := by
      congr 1
      · rw [hratio_end]
        ring
      · rw [qTransition_energy n j hj, hratio_start]
        ring

theorem qTransition_sum {q u : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hu : 0 ≤ u) (huq : u * q < 1) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), qTransition q u n j) = 1 := by
  induction n generalizing u with
  | zero => simp [qTransition_zero hq hq1]
  | succ n ih =>
    have haq : 0 ≤ u * q := mul_nonneg hu hq.le
    have hashift : (u * q) * q < 1 :=
      (mul_le_of_le_one_right haq hq1.le).trans_lt huq
    have hnext : qTransition q u n 0 +
        (∑ j ∈ Finset.range (n + 1), qTransition q u n (j + 1)) = 1 := by
      rw [add_comm, ← Finset.sum_range_succ', Finset.sum_range_succ,
        qTransition_eq_zero (Nat.lt_succ_self n), add_zero]
      exact ih hu huq
    have hzero : qTransition q u (n + 1) 0 =
        (1 - u * q ^ (n + 1)) * qTransition q u n 0 := by
      rw [qTransition_zero hq hq1, qTransition_zero hq hq1,
        qPochhammer_succ, pow_succ']
      ring
    calc
      _ = qTransition q u (n + 1) 0 +
          ∑ j ∈ Finset.range (n + 1), qTransition q u (n + 1) (j + 1) := by
        rw [Finset.sum_range_succ']
        ring
      _ = (1 - u * q ^ (n + 1)) * qTransition q u n 0 +
          ∑ j ∈ Finset.range (n + 1),
            ((1 - u * q ^ (n + 1)) * qTransition q u n (j + 1) +
              (u * q ^ (n + 1)) * qTransition q (u * q) n j) := by
        rw [hzero]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        exact qTransition_recurrence hq hq1 hu huq n j
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = (1 - u * q ^ (n + 1)) *
          (qTransition q u n 0 + ∑ j ∈ Finset.range (n + 1), qTransition q u n (j + 1)) +
          (u * q ^ (n + 1)) * ∑ j ∈ Finset.range (n + 1), qTransition q (u * q) n j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      _ = 1 := by
        rw [hnext, ih haq hashift]
        ring

theorem qTransition_tsum {q u : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hu : 0 ≤ u) (huq : u * q < 1) (n : ℕ) :
    (∑' j : ℕ, qTransition q u n j) = 1 := by
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun j hj =>
    qTransition_eq_zero (Nat.lt_of_succ_le
      (by simpa only [Finset.mem_range, not_lt] using hj)))]
  exact qTransition_sum hq hq1 hu huq n

variable (p : ℕ) [Fact p.Prime]

/-- Exact conversion of the auxiliary finite q-kernel to equation (7). -/
theorem qTransition_eq_transitionWeight (s : ℝ) (x y : ℕ) :
    qTransition (q p) ((p : ℝ) ^ (-s)) x y = transitionWeight p s x y := by
  have hp : (0 : ℝ) < p := lt_trans zero_lt_one (prime_real_one_lt p)
  have ha : (p : ℝ) ^ (-s) * q p = a p s := by
    rw [a_eq_u_div]
    rfl
  have he : q p ^ (y * y) * ((p : ℝ) ^ (-s)) ^ y =
      (p : ℝ) ^ (-(y : ℝ) ^ 2 - s * y) := by
    have hq : q p = (p : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      rfl
    rw [hq, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp]
    congr 1
    simp only [Nat.cast_mul]
    ring
  by_cases hy : y ≤ x
  · simp only [qTransition, qChoose, transitionWeight, hy, reduceIte, ha, he]
    ring
  · simp [qTransition, qChoose, transitionWeight, hy]

/-- Definition 1.7: every row is genuinely stochastic for the full range s>-1.
The finite normalization is proved by the q-Pascal recurrence above. -/
theorem transitionWeight_tsum {s : ℝ} (hs : -1 < s) (x : ℕ) :
    (∑' y : ℕ, transitionWeight p s x y) = 1 := by
  have hu : 0 ≤ (p : ℝ) ^ (-s) :=
    (Real.rpow_pos_of_pos (lt_trans zero_lt_one (prime_real_one_lt p)) _).le
  have huq : (p : ℝ) ^ (-s) * q p < 1 := by
    have he : (p : ℝ) ^ (-s) * q p = a p s := by rw [a_eq_u_div]; rfl
    rw [he]
    exact a_lt_one p hs
  simp_rw [← qTransition_eq_transitionWeight p s]
  exact qTransition_tsum (q_pos p) (q_lt_one p) hu huq x

end PadicHua
