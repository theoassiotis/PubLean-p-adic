module

public import LeanPadic.Singular.IntegerCoding
public import LeanPadic.Singular.FiniteLaw
public import LeanPadic.Haar.FullRank

/-! Total finite Hua mass is the literal sum of its proved singular-stratum
weights. No normalization is built into either side. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem finiteHua_univ_eq_tsum_weights {s : ℝ} (hs : -1 < s) (N : ℕ) :
    finiteHua p s N Set.univ =
      ∑' k : IntegerSpectrum N, ENNReal.ofReal (finiteSingularWeight p s N k) := by
  let S : IntegerSpectrum N → Set (FinMat p N) :=
    fun k => {Z | singularWitness p Z (integerSpectrumParameter k)}
  have hmeas (k : IntegerSpectrum N) : MeasurableSet (S k) :=
    singularStrataMeasurable p N _
  have hcover : (⋃ k, S k) = {Z | Z.det ≠ 0} := iUnion_integerSingularStrata p N
  have huniv : (Set.univ : Set (FinMat p N)) = {Z | Z.det = 0} ∪ ⋃ k, S k := by
    rw [hcover]
    ext Z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
    exact em (Z.det = 0)
  have hdisj : Disjoint {Z : FinMat p N | Z.det = 0} (⋃ k, S k) := by
    rw [hcover]
    exact Set.disjoint_left.mpr (fun Z hz hn => hn hz)
  rw [huniv, measure_union hdisj (MeasurableSet.iUnion hmeas),
    finiteHua_det_zero, zero_add,
    measure_iUnion (pairwiseDisjoint_integerSingularStrata p N) hmeas]
  apply tsum_congr
  intro k
  exact finiteSingularLaw31 p hs N k

theorem finiteHuaProbability_of_weight_tsum {s : ℝ} (hs : -1 < s) (N : ℕ)
    (weight_sum : (∑' k : IntegerSpectrum N,
      ENNReal.ofReal (finiteSingularWeight p s N k)) = 1) :
    IsProbabilityMeasure (finiteHua p s N) := by
  constructor
  rw [finiteHua_univ_eq_tsum_weights p hs N, weight_sum]

end PadicHua
