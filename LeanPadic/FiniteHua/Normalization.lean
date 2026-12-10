module

public import LeanPadic.Markov.Kernel

/-! Finite q-Chu–Vandermonde normalization, independently of Hua probability.
The weighted row identity below proves the finite initial law in Theorem 3.5
of arXiv:2009.04762v2 (Remark 3.6). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace PadicHua

/-- Falling q-factorial, extended by zero beyond its finite support. -/
def qFalling (q : ℝ) (m j : ℕ) : ℝ :=
  if j ≤ m then qPochhammer q q m / qPochhammer q q (m - j) else 0

@[simp] theorem qFalling_zero {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (m : ℕ) :
    qFalling q m 0 = 1 := by
  simp [qFalling, ne_of_gt (qPochhammer_pos hq.le hq1 hq.le hq1 m)]

theorem qFalling_succ {q : ℝ} (_hq : 0 < q) (_hq1 : q < 1) (m j : ℕ) :
    qFalling q (m + 1) (j + 1) = (1 - q ^ (m + 1)) * qFalling q m j := by
  by_cases hj : j ≤ m
  · simp only [qFalling, hj, Nat.add_le_add_iff_right, reduceIte,
      Nat.add_sub_add_right]
    rw [qPochhammer_succ, ← pow_succ']
    ring
  · simp only [qFalling, hj, show ¬j + 1 ≤ m + 1 by omega, reduceIte, mul_zero]

/-- A q-row tested against a falling factorial has an explicit finite product.
This is the polynomial form of terminating q-Chu–Vandermonde needed here. -/
theorem qTransition_falling_sum {q u : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hu : 0 ≤ u) (huq : u * q < 1) (n m : ℕ) :
    (∑ j ∈ Finset.range (n + 1), qTransition q u n j * qFalling q m j) =
      qPochhammer (u * q ^ (m + 1)) q n := by
  induction n generalizing u m with
  | zero => simp [qTransition_zero hq hq1, qFalling_zero hq hq1]
  | succ n ih =>
    have haq : 0 ≤ u * q := mul_nonneg hu hq.le
    have hashift : (u * q) * q < 1 :=
      (mul_le_of_le_one_right haq hq1.le).trans_lt huq
    cases m with
    | zero =>
      have hterm : ∀ j : ℕ, qTransition q u (n + 1) j * qFalling q 0 j =
          if j = 0 then qTransition q u (n + 1) 0 else 0 := by
        intro j
        by_cases hj : j = 0
        · subst j
          simp [qFalling_zero hq hq1]
        · simp [qFalling, hj]
      simp_rw [hterm]
      simp [qTransition_zero hq hq1]
    | succ m =>
      have hbase : qTransition q u (n + 1) 0 =
          (1 - u * q ^ (n + 1)) * qTransition q u n 0 := by
        rw [qTransition_zero hq hq1, qTransition_zero hq hq1,
          qPochhammer_succ, pow_succ']
        ring
      have hfirst : qTransition q u n 0 +
          (∑ j ∈ Finset.range (n + 1),
            qTransition q u n (j + 1) * qFalling q (m + 1) (j + 1)) =
          qPochhammer (u * q ^ (m + 1 + 1)) q n := by
        rw [add_comm, ← mul_one (qTransition q u n 0), ← qFalling_zero hq hq1 (m + 1)]
        change (∑ j ∈ Finset.range (n + 1),
          qTransition q u n (j + 1) * qFalling q (m + 1) (j + 1)) +
          qTransition q u n 0 * qFalling q (m + 1) 0 = _
        rw [← Finset.sum_range_succ' (f := fun j =>
          qTransition q u n j * qFalling q (m + 1) j), Finset.sum_range_succ,
          qTransition_eq_zero (Nat.lt_succ_self n), zero_mul, add_zero]
        exact ih hu huq (m + 1)
      calc
        _ = qTransition q u (n + 1) 0 +
            ∑ j ∈ Finset.range (n + 1),
              qTransition q u (n + 1) (j + 1) * qFalling q (m + 1) (j + 1) := by
          rw [Finset.sum_range_succ']
          simp only [qFalling_zero hq hq1, mul_one]
          ring
        _ = (1 - u * q ^ (n + 1)) * qTransition q u n 0 +
            ∑ j ∈ Finset.range (n + 1),
              ((1 - u * q ^ (n + 1)) *
                (qTransition q u n (j + 1) * qFalling q (m + 1) (j + 1)) +
              (u * q ^ (n + 1)) * (1 - q ^ (m + 1)) *
                (qTransition q (u * q) n j * qFalling q m j)) := by
          rw [hbase]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [qTransition_recurrence hq hq1 hu huq n j
            (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
          conv_lhs => rw [add_mul]
          rw [qFalling_succ hq hq1]
          ring
        _ = (1 - u * q ^ (n + 1)) *
            (qTransition q u n 0 + ∑ j ∈ Finset.range (n + 1),
              qTransition q u n (j + 1) * qFalling q (m + 1) (j + 1)) +
            (u * q ^ (n + 1)) * (1 - q ^ (m + 1)) *
              ∑ j ∈ Finset.range (n + 1), qTransition q (u * q) n j * qFalling q m j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
        _ = (1 - u * q ^ (n + 1)) * qPochhammer (u * q ^ (m + 1 + 1)) q n +
            (u * q ^ (n + 1)) * (1 - q ^ (m + 1)) *
              qPochhammer ((u * q) * q ^ (m + 1)) q n := by
          rw [hfirst, ih haq hashift m]
        _ = _ := by
          rw [qPochhammer_succ]
          have hshift : (u * q) * q ^ (m + 1) = u * q ^ (m + 1 + 1) := by
            rw [pow_succ']
            ring
          rw [hshift]
          rw [pow_succ']
          ring

/-- Splitting a finite q-product at an arbitrary finite position. -/
theorem qPochhammer_add (a q : ℝ) (m n : ℕ) :
    qPochhammer a q (m + n) =
      qPochhammer a q m * qPochhammer (a * q ^ m) q n := by
  unfold qPochhammer
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [pow_add]
  ring

/-- Terminating q-Chu–Vandermonde in the factorial form for finite Hua laws. -/
theorem qChuVandermonde_finiteHua {q u : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hu : 0 ≤ u) (huq : u * q < 1) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      (q ^ (j * j) * u ^ j) /
        (qPochhammer q q j * qPochhammer q q (n - j) ^ 2 *
          qPochhammer (u * q) q j)) =
      qPochhammer (u * q) q (2 * n) /
        (qPochhammer (u * q) q n ^ 2 * qPochhammer q q n ^ 2) := by
  have hQ (j : ℕ) : qPochhammer q q j ≠ 0 :=
    ne_of_gt (qPochhammer_pos hq.le hq1 hq.le hq1 j)
  have hA (j : ℕ) : qPochhammer (u * q) q j ≠ 0 :=
    ne_of_gt (qPochhammer_pos (mul_nonneg hu hq.le) huq hq.le hq1 j)
  have hprod : qPochhammer (u * q) q (2 * n) =
      qPochhammer (u * q) q n * qPochhammer (u * q ^ (n + 1)) q n := by
    rw [show 2 * n = n + n by omega, qPochhammer_add]
    congr 2
    rw [pow_succ']
    ring
  have hterm (j : ℕ) (hj : j ≤ n) :
      (q ^ (j * j) * u ^ j) /
          (qPochhammer q q j * qPochhammer q q (n - j) ^ 2 *
            qPochhammer (u * q) q j) =
        (qTransition q u n j * qFalling q n j) /
          (qPochhammer (u * q) q n * qPochhammer q q n ^ 2) := by
    simp only [qTransition, qFalling, qChoose, hj, reduceIte]
    field_simp [hQ, hA]
  calc
    _ = ∑ j ∈ Finset.range (n + 1),
        (qTransition q u n j * qFalling q n j) /
          (qPochhammer (u * q) q n * qPochhammer q q n ^ 2) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hterm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = qPochhammer (u * q ^ (n + 1)) q n /
        (qPochhammer (u * q) q n * qPochhammer q q n ^ 2) := by
      rw [← Finset.sum_div, qTransition_falling_sum hq hq1 hu huq]
    _ = _ := by
      rw [hprod]
      field_simp [hQ, hA]
  
variable (p : ℕ) [Fact p.Prime]

/-- The finite initial distribution of positive columns (Theorem 3.5,
with `y=N-x`) has total mass one without assuming finite Hua probability. -/
theorem finiteInitialWeight_sum {s : ℝ} (hs : -1 < s) (N : ℕ) :
    (∑ y ∈ Finset.range (N + 1),
      (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
        ((p : ℝ) ^ (-(y : ℝ) ^ 2 - s * y) /
          (qPochhammer (q p) (q p) y * qPochhammer (q p) (q p) (N - y) ^ 2 *
            qPochhammer (a p s) (q p) y))) = 1 := by
  have hp : (0 : ℝ) < p := lt_trans zero_lt_one (prime_real_one_lt p)
  let u : ℝ := (p : ℝ) ^ (-s)
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos hp _).le
  have ha : u * q p = a p s := by rw [a_eq_u_div]; rfl
  have he (y : ℕ) : q p ^ (y * y) * u ^ y =
      (p : ℝ) ^ (-(y : ℝ) ^ 2 - s * y) := by
    have hq : q p = (p : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; rfl
    rw [hq, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp]
    congr 1
    simp only [Nat.cast_mul]
    ring
  have hsum := qChuVandermonde_finiteHua (q_pos p) (q_lt_one p) hu
    (show u * q p < 1 by rw [ha]; exact a_lt_one p hs) N
  simp_rw [ha, he] at hsum
  rw [← Finset.mul_sum, hsum]
  unfold huaConstant
  field_simp [ne_of_gt (a_pochhammer_pos p hs N),
    ne_of_gt (a_pochhammer_pos p hs (2 * N)), ne_of_gt (q_pochhammer_pos p N)]

end PadicHua
