module

public import LeanPadic.FiniteHua.CornerConsistency
public import LeanPadic.FiniteHua.Probability
public import LeanPadic.Infinite.ConsistencyReduction
public import LeanPadic.Infinite.Action

/-! Existence and uniqueness of the infinite Hua probability, after the actual
finite normalization and corner-consistency inputs have been proved. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The exact passage following Proposition 1.5, with no analytic premise. -/
theorem infiniteHuaExistsUnique (s : ℝ) (hs : -1 < s) :
    ∃! μ : Measure (InfMat p), IsInfiniteHua p s μ :=
  infiniteHua_existsUnique_of_consistency p hs (fun N _ => finiteHua_map_nextCorner p hs N)

/-- The source measure is chosen only after its existence and uniqueness have
been established, and only on its admissible parameter range. -/
def infiniteHuaMeasure (s : ℝ) [hs : Fact (-1 < s)] : Measure (InfMat p) :=
  Classical.choose (infiniteHuaExistsUnique p s hs.out)

theorem infiniteHuaMeasure_spec (s : ℝ) [hs : Fact (-1 < s)] :
    IsInfiniteHua p s (infiniteHuaMeasure p s) :=
  (Classical.choose_spec (infiniteHuaExistsUnique p s hs.out)).1

instance infiniteHuaMeasure_isProbabilityMeasure (s : ℝ) [Fact (-1 < s)] :
    IsProbabilityMeasure (infiniteHuaMeasure p s) := (infiniteHuaMeasure_spec p s).1

theorem infiniteHuaMeasure_map_corner (s : ℝ) [Fact (-1 < s)] (N : ℕ) (hN : 1 ≤ N) :
    (infiniteHuaMeasure p s).map (corner p N) = finiteHua p s N :=
  (infiniteHuaMeasure_spec p s).2 N hN

theorem infiniteHuaMeasure_isInvariant (s : ℝ) [Fact (-1 < s)] :
    IsInvariant p (infiniteHuaMeasure p s) :=
  infiniteHua_invariant p s _ (infiniteHuaMeasure_spec p s)

theorem infiniteHuaMeasure_unique (s : ℝ) [Fact (-1 < s)] (μ : Measure (InfMat p))
    (hμ : IsInfiniteHua p s μ) : μ = infiniteHuaMeasure p s :=
  infiniteHua_unique p s μ _ hμ (infiniteHuaMeasure_spec p s)

end PadicHua
