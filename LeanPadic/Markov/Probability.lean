module

public import LeanPadic.Markov.Initial
public import Mathlib.Probability.Kernel.Basic

/-! Actual probability measures and the Markov kernel determined by
Definition 1.7, using its prescribed weights without rescaling. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem markov_normalizations {s : ℝ} (hs : -1 < s) :
    (∀ x y, 0 ≤ transitionWeight p s x y) ∧
    (∀ x, ∑' y : ℕ, transitionWeight p s x y = 1) ∧
    (∀ x, 0 ≤ initialWeight p s x) ∧ (∑' x : ℕ, initialWeight p s x = 1) :=
  ⟨transitionWeight_nonneg p hs, transitionWeight_tsum p hs,
    fun x => (initialWeight_pos p hs x).le, initialWeight_tsum p hs⟩

def initialMeasure (s : ℝ) : Measure ℕ :=
  Measure.sum (fun x : ℕ => ENNReal.ofReal (initialWeight p s x) • Measure.dirac x)

def transitionMeasure (s : ℝ) (x : ℕ) : Measure ℕ :=
  Measure.sum (fun y : ℕ => ENNReal.ofReal (transitionWeight p s x y) • Measure.dirac y)

instance initialMeasure_isProbabilityMeasure (s : ℝ) [hs : Fact (-1 < s)] :
    IsProbabilityMeasure (initialMeasure p s) := by
  constructor
  simp only [initialMeasure, Measure.sum_apply _ MeasurableSet.univ,
    Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => (initialWeight_pos p hs.out x).le)
    (initialWeight_summable p hs.out), initialWeight_tsum p hs.out, ENNReal.ofReal_one]

omit [Fact p.Prime] in
theorem transitionWeight_summable (s : ℝ) (x : ℕ) :
    Summable (transitionWeight p s x) := by
  apply summable_of_ne_finset_zero (s := Finset.range (x + 1))
  intro y hy
  exact transitionWeight_eq_zero_of_lt p s
    (Nat.lt_of_succ_le (by simpa only [Finset.mem_range, not_lt] using hy))

instance transitionMeasure_isProbabilityMeasure (s : ℝ) [hs : Fact (-1 < s)] (x : ℕ) :
    IsProbabilityMeasure (transitionMeasure p s x) := by
  constructor
  simp only [transitionMeasure, Measure.sum_apply _ MeasurableSet.univ,
    Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (transitionWeight_nonneg p hs.out x)
    (transitionWeight_summable p s x), transitionWeight_tsum p hs.out x, ENNReal.ofReal_one]

def huaMarkovKernel (s : ℝ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable (transitionMeasure p s)

instance huaMarkovKernel_isMarkov (s : ℝ) [hs : Fact (-1 < s)] :
    IsMarkovKernel (huaMarkovKernel p s) := by
  constructor
  intro x
  exact transitionMeasure_isProbabilityMeasure p s x

end PadicHua
