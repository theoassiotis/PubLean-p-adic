module

public import LeanPadic.Infinite.ThresholdBoundary
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Sequences

/-! Actual noise-coupled parameter continuity at a minus-infinity source tail. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace PadicHua

/-- The source tail is below every source coordinate. -/
theorem tailExponent_le_coordinate (k : Delta) (j : ℕ) : tailExponent k ≤ k.val j :=
  csInf_le (OrderBot.bddBelow (Set.range k.val)) ⟨j, rfl⟩

/-- At a minus-infinity tail, each fixed strict upper threshold prefix is
unchanged eventually along a convergent source-parameter sequence. -/
theorem eventually_threshold_prefix_of_tendsto_tail_bot (K : ℕ → Delta) (k : Delta)
    (hK : Tendsto K atTop (𝓝 k)) (hk : tailExponent k = ⊥) (m : ℤ) :
    ∃ r : ℕ, (∀ j : ℕ, j < r ↔ (m : Exponent) < k.val j) ∧
      ∀ᶠ n in atTop, (∀ j : Fin r, (K n).val j.val = k.val j.val) ∧
        tailExponent (K n) ≤ (m : Exponent) ∧
        (∀ j : ℕ, j < r ↔ (m : Exponent) < (K n).val j) := by
  have hm : tailExponent k < (m : Exponent) := by rw [hk]; exact WithBot.bot_lt_coe _
  obtain ⟨r, hr⟩ := exists_spectrum_threshold_prefix k m hm
  have hval : Tendsto (fun n => (K n).val) atTop (𝓝 k.val) :=
    continuous_subtype_val.tendsto k |>.comp hK
  have hcoord (j : ℕ) : Tendsto (fun n => (K n).val j) atTop (𝓝 (k.val j)) :=
    (continuous_apply j).tendsto k.val |>.comp hval
  have hfinite (j : Fin r) : ∀ᶠ n in atTop, (K n).val j.val = k.val j.val := by
    have hj := (hr j.val).mp j.isLt
    cases he : k.val j.val using WithBot.recBotCoe with
    | bot => exact False.elim (not_lt_bot (he ▸ hj))
    | coe z =>
      have hc := hcoord j.val
      rw [he, WithBot.nhds_coe, nhds_discrete, Filter.map_pure] at hc
      simpa only [he] using Filter.tendsto_pure.mp hc
  have hfin : ∀ᶠ n in atTop, ∀ j : Fin r, (K n).val j.val = k.val j.val :=
    eventually_all.mpr hfinite
  have hkr : k.val r ≤ (m : Exponent) := le_of_not_gt (fun h => by have := (hr r).mpr h; omega)
  have hkr' : k.val r < ((m + 1 : ℤ) : Exponent) :=
    hkr.trans_lt (WithBot.coe_lt_coe.mpr (by omega))
  have hnext : ∀ᶠ n in atTop, (K n).val r < ((m + 1 : ℤ) : Exponent) :=
    (hcoord r).eventually (Iio_mem_nhds hkr')
  refine ⟨r, hr, ?_⟩
  filter_upwards [hfin, hnext] with n hfin hnext
  have hle : (K n).val r ≤ (m : Exponent) := by
    cases he : (K n).val r using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe z =>
      rw [he, WithBot.coe_lt_coe] at hnext
      exact WithBot.coe_le_coe.mpr (by omega)
  refine ⟨hfin, (tailExponent_le_coordinate (K n) r).trans hle, fun j => ?_⟩
  by_cases hj : j < r
  · rw [hfin ⟨j, hj⟩]
    exact hr j
  · have hlow : (K n).val j ≤ (m : Exponent) :=
      ((K n).property (show r ≤ j by omega)).trans hle
    exact iff_of_false hj (not_lt_of_ge hlow)

variable (p : ℕ) [Fact p.Prime]

/-- The shared high prefix cancels exactly in the source series. -/
theorem norm_scaled_randomEntry_sub_le_one_of_shared_prefix (k l : Delta) (m : ℤ) (r : ℕ)
    (hk : tailExponent k ≤ (m : Exponent)) (hl : tailExponent l ≤ (m : Exponent))
    (hrk : ∀ j : ℕ, j < r ↔ (m : Exponent) < k.val j)
    (hrl : ∀ j : ℕ, j < r ↔ (m : Exponent) < l.val j)
    (hprefix : ∀ j : Fin r, k.val j.val = l.val j.val) (ω : Noise p) (i j : ℕ) :
    ‖(p : ℚ_[p]) ^ m * (randomEntry p k ω i j - randomEntry p l ω i j)‖ ≤ 1 := by
  have hremK := norm_thresholdRemainder_le_one_of_tail_le p k m hk r hrk ω m le_rfl i j
  have hremL := norm_thresholdRemainder_le_one_of_tail_le p l m hl r hrl ω m le_rfl i j
  have hsignal : (∑ n : Fin r, diagEntry p (k.val n.val) * (ω (0, n.val, i) : ℚ_[p]) *
      (ω (1, n.val, j) : ℚ_[p])) =
      ∑ n : Fin r, diagEntry p (l.val n.val) * (ω (0, n.val, i) : ℚ_[p]) *
        (ω (1, n.val, j) : ℚ_[p]) := by simp_rw [hprefix]
  have hdiff : (p : ℚ_[p]) ^ m * (randomEntry p k ω i j - randomEntry p l ω i j) =
      thresholdRemainder p k ω r m i j - thresholdRemainder p l ω r m i j := by
    rw [randomEntry_threshold_prefix_of_tail_le p k m hk r hrk ω i j,
      randomEntry_threshold_prefix_of_tail_le p l m hl r hrl ω i j, hsignal]
    unfold thresholdRemainder
    ring
  rw [hdiff, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hremK (by simpa using hremL))

/-- Undoing a uniformizer normalization converts the integral bound to a radius bound. -/
theorem norm_le_prime_zpow_of_scaled_norm_le_one (z : ℚ_[p]) (m : ℤ)
    (h : ‖(p : ℚ_[p]) ^ m * z‖ ≤ 1) : ‖z‖ ≤ (p : ℝ) ^ m := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  calc
    ‖z‖ = ‖(p : ℚ_[p]) ^ (-m) * ((p : ℚ_[p]) ^ m * z)‖ := by
      rw [zpow_neg, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hp), one_mul]
    _ = (p : ℝ) ^ m * ‖(p : ℚ_[p]) ^ m * z‖ := by rw [norm_mul, Padic.norm_p_zpow, neg_neg]
    _ ≤ (p : ℝ) ^ m := mul_le_of_le_one_right (by positivity) h

/-- Parameter convergence at a minus-infinity tail gives a uniform entrywise
bound for every noise realization, at every prescribed integral prime-power radius. -/
theorem eventually_randomEntry_sub_norm_le_prime_zpow (K : ℕ → Delta) (k : Delta)
    (hK : Tendsto K atTop (𝓝 k)) (hk : tailExponent k = ⊥) (m : ℤ) :
    ∀ᶠ n in atTop, ∀ ω : Noise p, ∀ i j : ℕ,
      ‖randomEntry p (K n) ω i j - randomEntry p k ω i j‖ ≤ (p : ℝ) ^ m := by
  obtain ⟨r, hr, hstable⟩ := eventually_threshold_prefix_of_tendsto_tail_bot K k hK hk m
  have htail : tailExponent k ≤ (m : Exponent) := by rw [hk]; exact bot_le
  filter_upwards [hstable] with n hn
  intro ω i j
  apply norm_le_prime_zpow_of_scaled_norm_le_one p
  exact norm_scaled_randomEntry_sub_le_one_of_shared_prefix p (K n) k m r
    hn.2.1 htail hn.2.2 hr hn.1 ω i j

/-- For every actual noise realization, the source random matrices converge in
the product topology when the limiting parameter has minus-infinity tail. -/
theorem tendsto_randomEntry_of_tail_bot (K : ℕ → Delta) (k : Delta)
    (hK : Tendsto K atTop (𝓝 k)) (hk : tailExponent k = ⊥) (ω : Noise p) :
    Tendsto (fun n => randomEntry p (K n) ω) atTop (𝓝 (randomEntry p k ω)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hinv : (p : ℝ)⁻¹ < 1 :=
    (inv_lt_one₀ (lt_trans zero_lt_one (prime_real_one_lt p))).mpr (prime_real_one_lt p)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hinv
  filter_upwards [eventually_randomEntry_sub_norm_le_prime_zpow p K k hK hk (-(M : ℤ))] with n hn
  rw [dist_eq_norm]
  apply (hn ω i j).trans_lt
  simpa only [zpow_neg, zpow_natCast, inv_pow] using hM

/-- The actual random matrices converge in distribution at every parameter
whose source tail is minus infinity. -/
theorem tendstoInDistribution_randomEntry_of_tail_bot (K : ℕ → Delta) (k : Delta)
    (hK : Tendsto K atTop (𝓝 k)) (hk : tailExponent k = ⊥) :
    TendstoInDistribution (fun n => randomEntry p (K n)) atTop (randomEntry p k)
      (fun _ => noiseLaw p) (noiseLaw p) := by
  apply tendstoInDistribution_of_ae_tendsto
  · intro n
    exact (randomEntry_measurable p (K n)).aemeasurable
  · exact (randomEntry_measurable p k).aemeasurable
  · exact Eventually.of_forall (tendsto_randomEntry_of_tail_bot p K k hK hk)

/-- Weak convergence of the actual source probability measures at a
minus-infinity-tail parameter. -/
theorem tendsto_ergodicLaw_of_tail_bot (K : ℕ → Delta) (k : Delta)
    (hK : Tendsto K atTop (𝓝 k)) (hk : tailExponent k = ⊥) :
    Tendsto (β := ProbabilityMeasure (InfMat p)) (fun n => (⟨ergodicLaw p (K n), inferInstance⟩ : ProbabilityMeasure (InfMat p)))
      atTop (𝓝 (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p))) :=
  (tendstoInDistribution_randomEntry_of_tail_bot p K k hK hk).tendsto

/-- The actual source map is continuous at each minus-infinity-tail parameter
for every fixed permitted noise realization. -/
theorem continuousAt_randomEntry_of_tail_bot (k : Delta) (hk : tailExponent k = ⊥) (ω : Noise p) :
    ContinuousAt (fun l : Delta => randomEntry p l ω) k := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro K hK
  exact tendsto_randomEntry_of_tail_bot p K k hK hk ω

/-- The actual source probability-law map is weakly continuous at every
parameter whose tail is minus infinity. -/
theorem continuousAt_ergodicLaw_of_tail_bot (k : Delta) (hk : tailExponent k = ⊥) :
    ContinuousAt (Y := ProbabilityMeasure (InfMat p))
      (fun l : Delta => ⟨ergodicLaw p l, inferInstance⟩) k := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro K hK
  exact tendsto_ergodicLaw_of_tail_bot p K k hK hk

end PadicHua
