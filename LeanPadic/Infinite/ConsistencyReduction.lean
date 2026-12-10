module

public import LeanPadic.Haar.ScalarHua
public import LeanPadic.Infinite.Construction

/-! Once Proposition 1.5 is supplied, the checked scalar normalization forces
all finite normalizations, and the checked construction gives the infinite law.
The corner-consistency hypothesis is discharged downstream in `HuaMeasure`. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem finiteHua_probability_of_consistency {s : ℝ} (hs : -1 < s)
    (finite_consistency : ∀ N : ℕ, 1 ≤ N →
      (finiteHua p s (N + 1)).map (nextCorner p N) = finiteHua p s N)
    (N : ℕ) (hN : 1 ≤ N) : IsProbabilityMeasure (finiteHua p s N) := by
  have h : ∀ n : ℕ, IsProbabilityMeasure (finiteHua p s (n + 1)) := by
    intro n
    induction n with
    | zero => exact finiteHuaProbability_one p hs
    | succ n ih =>
      have hm : IsProbabilityMeasure
          ((finiteHua p s (n + 1 + 1)).map (nextCorner p (n + 1))) := by
        rw [finite_consistency (n + 1) (by omega)]
        exact ih
      let : IsProbabilityMeasure
          ((finiteHua p s (n + 1 + 1)).map (nextCorner p (n + 1))) := hm
      apply Measure.isProbabilityMeasure_of_map (f := nextCorner p (n + 1))
      apply Measurable.aemeasurable
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  exact h n

/-- This result still assumes the full analytic content of Proposition 1.5. -/
theorem infiniteHua_existsUnique_of_consistency {s : ℝ} (hs : -1 < s)
    (finite_consistency : ∀ N : ℕ, 1 ≤ N →
      (finiteHua p s (N + 1)).map (nextCorner p N) = finiteHua p s N) :
    ∃! μ : Measure (InfMat p), IsInfiniteHua p s μ :=
  infiniteHua_existsUnique_of_finite_probability_consistency p s
    (finiteHua_probability_of_consistency p hs finite_consistency) finite_consistency

end PadicHua
