module

public import LeanPadic.Markov.Kernel
public import Mathlib.Analysis.Normed.Group.Tannery

/-! The initial weight in Definition 1.7 of arXiv:2009.04762v2 has total mass
one. The proof takes the limit of the finite stochastic rows, using a geometric
bound valid throughout the full parameter range `s > -1`. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped BigOperators Classical

namespace PadicHua

/-- Positive q-Pochhammer partial products decrease in their length. -/
theorem qPochhammer_antitone {a q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hq : 0 ≤ q) (hq1 : q < 1) : Antitone (qPochhammer a q) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [qPochhammer_succ]
  apply mul_le_of_le_one_right (qPochhammer_pos ha ha1 hq hq1 n).le
  have hnonneg : 0 ≤ a * q ^ n := mul_nonneg ha (pow_nonneg hq n)
  linarith

/-- All partial products lie between their positive infinite product and one. -/
theorem qPochhammerInf_le_partial_le_one {a q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    qPochhammerInf a q ≤ qPochhammer a q n ∧ qPochhammer a q n ≤ 1 := by
  have hm := qPochhammer_antitone ha ha1 hq hq1
  exact ⟨hm.le_of_tendsto (qPochhammer_tendsto ha ha1 hq hq1) n,
    (hm (Nat.zero_le n)).trans_eq (qPochhammer_zero a q)⟩

variable (p : ℕ) [Fact p.Prime]

/-- Fixed finite-row entries converge to the prescribed initial weight. -/
theorem tendsto_transitionWeight_initialWeight {s : ℝ} (hs : -1 < s) (x : ℕ) :
    Tendsto (fun n : ℕ => transitionWeight p s n x) atTop
      (𝓝 (initialWeight p s x)) := by
  have hQ := qPochhammer_tendsto (q_pos p).le (q_lt_one p) (q_pos p).le (q_lt_one p)
  have hA := qPochhammer_tendsto (a_pos p s).le (a_lt_one p hs)
    (q_pos p).le (q_lt_one p)
  have hQinf : qPochhammerInf (q p) (q p) ≠ 0 :=
    ne_of_gt (qPochhammerInf_pos (q_pos p).le (q_lt_one p) (q_pos p).le (q_lt_one p))
  have hQx := ne_of_gt (q_pochhammer_pos p x)
  have hAx := ne_of_gt (a_pochhammer_pos p hs x)
  have hF : Tendsto (fun n : ℕ =>
      (p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) * qPochhammer (q p) (q p) n *
        qPochhammer (a p s) (q p) n /
        (qPochhammer (q p) (q p) x * qPochhammer (q p) (q p) (n - x) *
          qPochhammer (a p s) (q p) x)) atTop
      (𝓝 ((p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) * qPochhammerInf (q p) (q p) *
        qPochhammerInf (a p s) (q p) /
        (qPochhammer (q p) (q p) x * qPochhammerInf (q p) (q p) *
          qPochhammer (a p s) (q p) x))) := by
    exact ((tendsto_const_nhds.mul hQ).mul hA).div
      ((tendsto_const_nhds.mul (hQ.comp (tendsto_sub_atTop_nat x))).mul tendsto_const_nhds)
      (mul_ne_zero (mul_ne_zero hQx hQinf) hAx)
  have heq : (fun n : ℕ =>
      (p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) * qPochhammer (q p) (q p) n *
        qPochhammer (a p s) (q p) n /
        (qPochhammer (q p) (q p) x * qPochhammer (q p) (q p) (n - x) *
          qPochhammer (a p s) (q p) x)) =ᶠ[atTop]
      (fun n => transitionWeight p s n x) := by
    filter_upwards [eventually_ge_atTop x] with n hn
    simp only [transitionWeight, hn, reduceIte]
  have hlim : (p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) * qPochhammerInf (q p) (q p) *
        qPochhammerInf (a p s) (q p) /
        (qPochhammer (q p) (q p) x * qPochhammerInf (q p) (q p) *
          qPochhammer (a p s) (q p) x) = initialWeight p s x := by
    unfold initialWeight
    field_simp
  rw [hlim] at hF
  exact hF.congr' heq

/-- The quadratic spectral factor is dominated by the geometric ratio `a=p^(-1-s)`.
This works when `-1<s<0` as well as when `s` is nonnegative. -/
theorem initial_energy_le_geometric (s : ℝ) (x : ℕ) :
    (p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) ≤ a p s ^ x := by
  have hp : (0 : ℝ) < p := lt_trans zero_lt_one (prime_real_one_lt p)
  rw [a, ← Real.rpow_mul_natCast hp.le]
  apply Real.rpow_le_rpow_of_exponent_le (prime_real_one_lt p).le
  have hx : (x : ℝ) ≤ (x : ℝ) * x := by exact_mod_cast Nat.le_mul_self x
  nlinarith

/-- Every finite row has the same summable geometric majorant. -/
theorem transitionWeight_le_geometric {s : ℝ} (hs : -1 < s) (n x : ℕ) :
    transitionWeight p s n x ≤
      (qPochhammerInf (q p) (q p) ^ 2 * qPochhammerInf (a p s) (q p))⁻¹ * a p s ^ x := by
  let Q := qPochhammer (q p) (q p)
  let A := qPochhammer (a p s) (q p)
  let Qinf := qPochhammerInf (q p) (q p)
  let Ainf := qPochhammerInf (a p s) (q p)
  have hQinf : 0 < Qinf :=
    qPochhammerInf_pos (q_pos p).le (q_lt_one p) (q_pos p).le (q_lt_one p)
  have hAinf : 0 < Ainf := (hua_pochhammer_converges_positive p hs).2
  have hQ (j : ℕ) : Qinf ≤ Q j ∧ Q j ≤ 1 :=
    qPochhammerInf_le_partial_le_one (q_pos p).le (q_lt_one p)
      (q_pos p).le (q_lt_one p) j
  have hA (j : ℕ) : Ainf ≤ A j ∧ A j ≤ 1 :=
    qPochhammerInf_le_partial_le_one (a_pos p s).le (a_lt_one p hs)
      (q_pos p).le (q_lt_one p) j
  have hQpos (j : ℕ) : 0 < Q j := q_pochhammer_pos p j
  have hApos (j : ℕ) : 0 < A j := a_pochhammer_pos p hs j
  have hDpos : 0 < Qinf * Qinf * Ainf := mul_pos (mul_pos hQinf hQinf) hAinf
  have hboundpos : 0 ≤ (Qinf * Qinf * Ainf)⁻¹ * a p s ^ x :=
    mul_nonneg (inv_nonneg.mpr hDpos.le) (pow_nonneg (a_pos p s).le x)
  by_cases hx : x ≤ n
  · change transitionWeight p s n x ≤ (Qinf ^ 2 * Ainf)⁻¹ * a p s ^ x
    simp only [transitionWeight, hx, reduceIte]
    change (p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) * Q n * A n /
      (Q x * Q (n - x) * A x) ≤ (Qinf ^ 2 * Ainf)⁻¹ * a p s ^ x
    have hE : 0 ≤ (p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) := Real.rpow_nonneg
      (lt_trans zero_lt_one (prime_real_one_lt p)).le _
    have hnum : (p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) * Q n * A n ≤
        (p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) :=
      (mul_le_of_le_one_right (mul_nonneg hE (hQpos n).le) (hA n).2).trans
        (mul_le_of_le_one_right hE (hQ n).2)
    have hden : Qinf * Qinf * Ainf ≤ Q x * Q (n - x) * A x :=
      mul_le_mul (mul_le_mul (hQ x).1 (hQ (n - x)).1 hQinf.le (hQpos x).le)
        (hA x).1 hAinf.le (mul_nonneg (hQpos x).le (hQpos (n - x)).le)
    calc
      _ ≤ (p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) / (Q x * Q (n - x) * A x) :=
        div_le_div_of_nonneg_right hnum
          (mul_nonneg (mul_nonneg (hQpos x).le (hQpos (n - x)).le) (hApos x).le)
      _ ≤ (p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) / (Qinf * Qinf * Ainf) :=
        div_le_div_of_nonneg_left hE hDpos hden
      _ ≤ a p s ^ x / (Qinf * Qinf * Ainf) :=
        div_le_div_of_nonneg_right (initial_energy_le_geometric p s x) hDpos.le
      _ = _ := by rw [pow_two]; ring
  · simp only [transitionWeight, hx, reduceIte]
    simpa only [pow_two] using hboundpos

/-- The prescribed initial weights also obey the same geometric majorant. -/
theorem initialWeight_le_geometric {s : ℝ} (hs : -1 < s) (x : ℕ) :
    initialWeight p s x ≤
      (qPochhammerInf (q p) (q p) ^ 2 * qPochhammerInf (a p s) (q p))⁻¹ * a p s ^ x := by
  exact le_of_tendsto (tendsto_transitionWeight_initialWeight p hs x)
    (Filter.Eventually.of_forall (fun n => transitionWeight_le_geometric p hs n x))

/-- Initial weights are genuinely summable throughout the full source range. -/
theorem initialWeight_summable {s : ℝ} (hs : -1 < s) : Summable (initialWeight p s) := by
  exact ((summable_geometric_of_lt_one (a_pos p s).le (a_lt_one p hs)).mul_left
    (qPochhammerInf (q p) (q p) ^ 2 * qPochhammerInf (a p s) (q p))⁻¹).of_nonneg_of_le
      (fun x => (initialWeight_pos p hs x).le) (initialWeight_le_geometric p hs)

/-- Definition 1.7: the prescribed initial weight has total mass one. -/
theorem initialWeight_tsum {s : ℝ} (hs : -1 < s) :
    (∑' x : ℕ, initialWeight p s x) = 1 := by
  have hsum := (summable_geometric_of_lt_one (a_pos p s).le (a_lt_one p hs)).mul_left
    (qPochhammerInf (q p) (q p) ^ 2 * qPochhammerInf (a p s) (q p))⁻¹
  have hlim : Tendsto (fun n : ℕ => ∑' x : ℕ, transitionWeight p s n x) atTop
      (𝓝 (∑' x : ℕ, initialWeight p s x)) := by
    apply tendsto_tsum_of_dominated_convergence hsum
      (tendsto_transitionWeight_initialWeight p hs)
    exact Filter.Eventually.of_forall (fun n x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (transitionWeight_nonneg p hs n x)]
      exact transitionWeight_le_geometric p hs n x)
  simp only [transitionWeight_tsum p hs] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end PadicHua
