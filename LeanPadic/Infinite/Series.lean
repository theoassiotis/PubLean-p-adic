module

public import LeanPadic.Conventions
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-! The genuine tail limit and everywhere convergence in Definition 1.1 and
its footnote, arXiv:2009.04762v2. The noise coordinates are arbitrary p-adic
integers; no almost-sure exceptional set is required. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped BigOperators Classical

namespace PadicHua

/-- An antitone spectrum converges to its infimum tail exponent. -/
theorem tailExponent_isLimit (k : Delta) :
    Tendsto k.val atTop (𝓝 (tailExponent k)) := by
  simpa only [tailExponent, sInf_range] using
    tendsto_atTop_ciInf k.property (OrderBot.bddBelow (Set.range k.val))

variable (p : ℕ) [Fact p.Prime]

/-- Order bounds on exponents give the corresponding norm bounds, including bottom. -/
theorem norm_diagEntry_le_of_le (z : Exponent) (m : ℤ) (hm : z ≤ (m : Exponent)) :
    ‖diagEntry p z‖ ≤ (p : ℝ) ^ m := by
  cases z using WithBot.recBotCoe with
  | bot => simpa only [diagEntry_bot, norm_zero] using zpow_nonneg (by positivity : (0 : ℝ) ≤ p) m
  | coe z =>
    rw [norm_diagEntry_coe]
    apply zpow_le_zpow_right₀
    · exact_mod_cast (Fact.out : p.Prime).one_lt.le
    · exact WithBot.coe_le_coe.mp hm

/-- The diagonal coefficient tends to zero when exponents tend to minus infinity. -/
theorem tendsto_diagEntry_of_tendsto_bot {k : ℕ → Exponent}
    (hk : Tendsto k atTop (𝓝 ⊥)) :
    Tendsto (fun n => diagEntry p (k n)) atTop (𝓝 0) := by
  apply NormedAddGroup.tendsto_nhds_zero.mpr
  intro ε hε
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hinv : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hp
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hinv
  have hsmall : ∀ᶠ n in atTop, k n < ((-(M : ℤ) : ℤ) : Exponent) :=
    hk.eventually (Iio_mem_nhds (WithBot.bot_lt_coe _))
  filter_upwards [hsmall] with n hn
  apply (norm_diagEntry_le_of_le p (k n) (-(M : ℤ)) hn.le).trans_lt
  simpa only [zpow_neg, zpow_natCast, inv_pow] using hM

/-- The source summation cutoff removes the finite tail, or its diagonal
coefficients tend to zero when the tail is minus infinity. -/
theorem tendsto_cutoff_diagEntry (k : Delta) :
    Tendsto (fun n : ℕ => if tailExponent k < k.val n then diagEntry p (k.val n) else 0)
      atTop (𝓝 0) := by
  have hk := tailExponent_isLimit k
  cases htail : tailExponent k using WithBot.recBotCoe with
  | bot =>
    have hlim : Tendsto (fun n => diagEntry p (k.val n)) atTop (𝓝 0) :=
      tendsto_diagEntry_of_tendsto_bot p (htail ▸ hk)
    convert hlim using 1
    funext n
    by_cases hn : (⊥ : Exponent) < k.val n
    · simp only [ite_eq_left hn]
    · have heq : k.val n = ⊥ := le_bot_iff.mp (le_of_not_gt hn)
      simp only [heq, lt_self_iff_false, ite_false, diagEntry_bot]
  | coe z =>
    rw [htail, WithBot.nhds_coe, nhds_discrete, Filter.map_pure] at hk
    have heq : ∀ᶠ n in atTop, k.val n = (z : Exponent) := Filter.tendsto_pure.mp hk
    apply tendsto_const_nhds.congr'
    filter_upwards [heq] with n hn
    simp only [hn, lt_self_iff_false, ite_false]

/-- Arbitrary unit-ball noise cannot increase the cutoff coefficient norm. -/
theorem cutoff_noise_norm_le (k : Delta) (ω : Noise p) (i j n : ℕ) :
    ‖if tailExponent k < k.val n then
      diagEntry p (k.val n) * (ω (0, n, i) : ℚ_[p]) * (ω (1, n, j) : ℚ_[p]) else 0‖ ≤
      ‖if tailExponent k < k.val n then diagEntry p (k.val n) else 0‖ := by
  by_cases hn : tailExponent k < k.val n
  · simp only [ite_eq_left hn, norm_mul]
    have h0 : ‖(ω (0, n, i) : ℚ_[p])‖ ≤ 1 := by
      simpa only [PadicInt.norm_coe] using PadicInt.norm_le_one (ω (0, n, i))
    have h1 : ‖(ω (1, n, j) : ℚ_[p])‖ ≤ 1 := by
      simpa only [PadicInt.norm_coe] using PadicInt.norm_le_one (ω (1, n, j))
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1).trans
      (mul_le_of_le_one_right (norm_nonneg _) h0)
  · simp only [ite_eq_right hn, norm_zero, le_refl]

/-- The actual summands defining every random matrix entry tend to zero everywhere. -/
theorem tendsto_ergodic_summand (k : Delta) (ω : Noise p) (i j : ℕ) :
    Tendsto (fun n : ℕ => if tailExponent k < k.val n then
      diagEntry p (k.val n) * (ω (0, n, i) : ℚ_[p]) * (ω (1, n, j) : ℚ_[p]) else 0)
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_cutoff_diagEntry p k)
  exact squeeze_zero (fun n => norm_nonneg _) (cutoff_noise_norm_le p k ω i j) hlim

/-- Definition 1.1's series converges for every permitted noise realization,
including finite integer tails and the minus-infinity tail. -/
theorem ergodicSeries_converges (k : Delta) (ω : Noise p) (i j : ℕ) :
    Summable (fun n : ℕ => if tailExponent k < k.val n then
      diagEntry p (k.val n) * (ω (0, n, i) : ℚ_[p]) * (ω (1, n, j) : ℚ_[p]) else 0) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_ergodic_summand p k ω i j

end PadicHua
