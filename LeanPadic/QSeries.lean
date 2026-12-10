module

public import LeanPadic.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Positivity and genuine convergence of the q-products in Definitions 1.4
and 1.7 and equation (8), arXiv:2009.04762v2. -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped BigOperators

namespace PadicHua

theorem qPochhammer_factor_pos {a q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hq : 0 ≤ q) (hq1 : q < 1) (j : ℕ) : 0 < 1 - a * q ^ j := by
  have hp : q ^ j ≤ 1 := pow_le_one₀ hq hq1.le
  have hm : a * q ^ j ≤ a := mul_le_of_le_one_right ha hp
  linarith

theorem qPochhammer_pos {a q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) : 0 < qPochhammer a q n := by
  exact Finset.prod_pos (fun j _ => qPochhammer_factor_pos ha ha1 hq hq1 j)

theorem qPochhammer_multipliable {a q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hq : 0 ≤ q) (hq1 : q < 1) : Multipliable (fun j : ℕ => 1 - a * q ^ j) := by
  have hs : Summable (fun j : ℕ => a * q ^ j) :=
    (summable_geometric_of_lt_one hq hq1).mul_left a
  have hl : Summable (fun j : ℕ => Real.log (1 - a * q ^ j)) := by
    simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  exact Real.multipliable_of_summable_log
    (qPochhammer_factor_pos ha ha1 hq hq1) hl

theorem qPochhammerInf_pos {a q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hq : 0 ≤ q) (hq1 : q < 1) : 0 < qPochhammerInf a q := by
  have hs : Summable (fun j : ℕ => a * q ^ j) :=
    (summable_geometric_of_lt_one hq hq1).mul_left a
  have hl : Summable (fun j : ℕ => Real.log (1 - a * q ^ j)) := by
    simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  rw [qPochhammerInf, ← Real.rexp_tsum_eq_tprod
    (qPochhammer_factor_pos ha ha1 hq hq1) hl]
  exact Real.exp_pos _

theorem qPochhammer_tendsto {a q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hq : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (qPochhammer a q) atTop (𝓝 (qPochhammerInf a q)) := by
  exact (qPochhammer_multipliable ha ha1 hq hq1).hasProd.tendsto_prod_nat

variable (p : ℕ) [Fact p.Prime]

theorem prime_real_one_lt : (1 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

theorem q_pos : 0 < q p := inv_pos.mpr (lt_trans zero_lt_one (prime_real_one_lt p))

theorem q_lt_one : q p < 1 := by
  exact (inv_lt_one₀ (lt_trans zero_lt_one (prime_real_one_lt p))).mpr
    (prime_real_one_lt p)

theorem a_pos (s : ℝ) : 0 < a p s :=
  Real.rpow_pos_of_pos (lt_trans zero_lt_one (prime_real_one_lt p)) _

theorem a_lt_one {s : ℝ} (hs : -1 < s) : a p s < 1 := by
  exact Real.rpow_lt_one_of_one_lt_of_neg (prime_real_one_lt p) (by linarith)

/-- The infinite-product convergence and positivity, proved for the full strict range s > -1. -/
theorem hua_pochhammer_converges_positive {s : ℝ} (hs : -1 < s) :
    Multipliable (fun j : ℕ => 1 - a p s * q p ^ j) ∧
      0 < qPochhammerInf (a p s) (q p) :=
  ⟨qPochhammer_multipliable (a_pos p s).le (a_lt_one p hs) (q_pos p).le (q_lt_one p),
    qPochhammerInf_pos (a_pos p s).le (a_lt_one p hs) (q_pos p).le (q_lt_one p)⟩

theorem huaConstant_pos {s : ℝ} (hs : -1 < s) (N : ℕ) : 0 < huaConstant p s N := by
  have hp (n : ℕ) : 0 < qPochhammer (a p s) (q p) n :=
    qPochhammer_pos (a_pos p s).le (a_lt_one p hs) (q_pos p).le (q_lt_one p) n
  exact div_pos (sq_pos_of_pos (hp N)) (hp (2 * N))

theorem q_pochhammer_pos (n : ℕ) : 0 < qPochhammer (q p) (q p) n :=
  qPochhammer_pos (q_pos p).le (q_lt_one p) (q_pos p).le (q_lt_one p) n

theorem a_pochhammer_pos {s : ℝ} (hs : -1 < s) (n : ℕ) :
    0 < qPochhammer (a p s) (q p) n :=
  qPochhammer_pos (a_pos p s).le (a_lt_one p hs) (q_pos p).le (q_lt_one p) n

@[simp] theorem qPochhammer_zero (a q : ℝ) : qPochhammer a q 0 = 1 := by
  simp [qPochhammer]

theorem qPochhammer_succ (a q : ℝ) (n : ℕ) :
    qPochhammer a q (n + 1) = qPochhammer a q n * (1 - a * q ^ n) := by
  simp [qPochhammer, Finset.prod_range_succ]

theorem transitionWeight_pos {s : ℝ} (hs : -1 < s) {x y : ℕ} (hy : y ≤ x) :
    0 < transitionWeight p s x y := by
  simp only [transitionWeight, hy, reduceIte]
  exact div_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos
      (lt_trans zero_lt_one (prime_real_one_lt p)) _) (q_pochhammer_pos p x))
      (a_pochhammer_pos p hs x))
    (mul_pos (mul_pos (q_pochhammer_pos p y) (q_pochhammer_pos p (x - y)))
      (a_pochhammer_pos p hs y))

theorem transitionWeight_nonneg {s : ℝ} (hs : -1 < s) (x y : ℕ) :
    0 ≤ transitionWeight p s x y := by
  by_cases hy : y ≤ x
  · exact (transitionWeight_pos p hs hy).le
  · simp [transitionWeight, hy]

omit [Fact p.Prime] in
theorem transitionWeight_eq_zero_of_lt (s : ℝ) {x y : ℕ} (hxy : x < y) :
    transitionWeight p s x y = 0 := by
  simp [transitionWeight, Nat.not_le.mpr hxy]

theorem initialWeight_pos {s : ℝ} (hs : -1 < s) (x : ℕ) :
    0 < initialWeight p s x := by
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one (prime_real_one_lt p)) _)
      (hua_pochhammer_converges_positive p hs).2)
    (mul_pos (q_pochhammer_pos p x) (a_pochhammer_pos p hs x))

omit [Fact p.Prime] in
@[simp] theorem transitionWeight_zero_zero (s : ℝ) : transitionWeight p s 0 0 = 1 := by
  simp [transitionWeight]

omit [Fact p.Prime] in
@[simp] theorem initialWeight_zero (s : ℝ) :
    initialWeight p s 0 = qPochhammerInf (a p s) (q p) := by
  simp [initialWeight]

theorem transitionWeight_to_zero (s : ℝ) (x : ℕ) :
    transitionWeight p s x 0 = qPochhammer (a p s) (q p) x := by
  simp only [transitionWeight, Nat.zero_le, reduceIte, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, mul_zero, sub_self, Real.rpow_zero,
    one_mul, qPochhammer_zero, Nat.sub_zero, mul_one]
  exact mul_div_cancel_left₀ _ (ne_of_gt (q_pochhammer_pos p x))

theorem partitionWeight_pos {s : ℝ} (hs : -1 < s) (lam : Partition) :
    0 < partitionWeight p s lam := by
  exact div_pos
    (mul_pos (hua_pochhammer_converges_positive p hs).2
      (Real.rpow_pos_of_pos (lt_trans zero_lt_one (prime_real_one_lt p)) _))
    (Finset.prod_pos fun i _ => q_pochhammer_pos p (multiplicity lam (i + 1)))

/-- Parameter conversion in Remark 1.10: a=u/p, with u=p^(-s). -/
theorem a_eq_u_div (s : ℝ) : a p s = (p : ℝ) ^ (-s) / p := by
  have hp := lt_trans zero_lt_one (prime_real_one_lt p)
  rw [a, show -1 - s = -s - 1 by ring, Real.rpow_sub hp, Real.rpow_one]

/-- The explicit Fulman mass comparison in Remark 1.10, for the full
 range. This algebraic identity does not assert a probability law
or replace the separate Hall–Littlewood polynomial interpretation. -/
theorem partitionWeight_eq_fulmanWeight (s : ℝ) (lam : Partition) :
    partitionWeight p s lam = fulmanWeight ((p : ℝ) ^ (-s)) (p : ℝ) lam := by
  have hp := lt_trans zero_lt_one (prime_real_one_lt p)
  have hexp : (p : ℝ) ^ (-(columnSquareSum lam : ℝ) - s * partitionSize lam) =
      ((p : ℝ) ^ (-s)) ^ partitionSize lam / (p : ℝ) ^ columnSquareSum lam := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast,
      ← Real.rpow_sub hp]
    congr 1
    ring
  unfold partitionWeight fulmanWeight
  rw [a_eq_u_div p s, hexp]
  simp only [q]
  ring

end PadicHua
