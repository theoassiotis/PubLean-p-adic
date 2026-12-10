module

public import LeanPadic.FiniteHua.ProbabilityFromWeights
public import LeanPadic.FiniteHua.SignedNormalization

/-! Actual finite Hua probability normalization, Definition 1.4, obtained by
summing the literal singular masses of Proposition 3.1. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem finiteHua_isProbabilityMeasure {s : ℝ} (hs : -1 < s) (N : ℕ) :
    IsProbabilityMeasure (finiteHua p s N) :=
  finiteHuaProbability_of_weight_tsum p hs N (finiteSingularWeight_tsum_ofReal p hs N)

instance finiteHua_probability (s : ℝ) [hs : Fact (-1 < s)] (N : ℕ) :
    IsProbabilityMeasure (finiteHua p s N) := finiteHua_isProbabilityMeasure p hs.out N

/-- The exact source parameter range and dimension statement. -/
theorem finiteHuaProbability (s : ℝ) (hs : -1 < s) (N : ℕ) (_hN : 1 ≤ N) :
    IsProbabilityMeasure (finiteHua p s N) := finiteHua_isProbabilityMeasure p hs N

end PadicHua
