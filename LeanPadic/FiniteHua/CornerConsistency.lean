module

public import LeanPadic.Corner.FiberIntegral

/-! Adjacent-corner consistency of the finite Hua measures,
Proposition 1.5 of arXiv:2009.04762v2. The checked proof evaluates both actual
coordinate fibers using rectangular gamma and radial Haar integration.
Neretin's primary source is arXiv:1205.2113, Theorem 1.3 and §4.1; his proof
uses quasiiinvariance uniqueness rather than this direct integration route. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem measurable_nextCorner (N : ℕ) : Measurable (nextCorner p N) :=
  measurable_fst.comp (cornerBlockMeasurableEquiv p N).measurable

/-- Tonelli in the actual final-row/final-column coordinates. -/
theorem lintegral_matrixHaar_blocks (N : ℕ) (f : FinMat p (N + 1) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ Z, f Z ∂matrixHaar p (N + 1) =
      ∫⁻ A, ∫⁻ v, f (appendCorner p A v) ∂cornerFiberHaar p N ∂matrixHaar p N := by
  let e := cornerBlockMeasurableEquiv p N
  have h : ∫⁻ Z, f (e.symm (e Z)) ∂matrixHaar p (N + 1) =
      ∫⁻ z, f (e.symm z) ∂(matrixHaar p N).prod (cornerFiberHaar p N) :=
    (measurePreserving_cornerBlockEquiv p N).lintegral_comp (hf.comp e.symm.measurable)
  have h' : ∫⁻ Z, f Z ∂matrixHaar p (N + 1) =
      ∫⁻ z, f (e.symm z) ∂(matrixHaar p N).prod (cornerFiberHaar p N) := by
    simpa only [MeasurableEquiv.symm_apply_apply] using h
  rw [h']
  exact lintegral_prod _ (hf.comp e.symm.measurable).aemeasurable

/-- The exact Radon–Nikodym density of the adjacent-corner pushforward. -/
def cornerFiberDensity (s : ℝ) (N : ℕ) (A : FinMat p N) : ℝ≥0∞ :=
  ∫⁻ v, huaDensity p s (N + 1) (appendCorner p A v) ∂cornerFiberHaar p N

theorem measurable_cornerFiberDensity (s : ℝ) (N : ℕ) :
    Measurable (cornerFiberDensity p s N) := by
  have h : Measurable (Function.uncurry (fun A v =>
      huaDensity p s (N + 1) (appendCorner p A v))) :=
    (measurable_huaDensity p s (N + 1)).comp
      (continuous_appendCorner p N).measurable
  exact h.lintegral_prod_right

/-- This unconditional identity isolates the remaining analytic computation. -/
theorem finiteHua_map_nextCorner_eq_withDensity_fiber (s : ℝ) (N : ℕ) :
    (finiteHua p s (N + 1)).map (nextCorner p N) =
      (matrixHaar p N).withDensity (cornerFiberDensity p s N) := by
  ext A hA
  rw [Measure.map_apply (measurable_nextCorner p N) hA]
  change (matrixHaar p (N + 1)).withDensity (huaDensity p s (N + 1))
    ((nextCorner p N) ⁻¹' A) = _
  rw [withDensity_apply _ ((measurable_nextCorner p N) hA), withDensity_apply _ hA,
    ← lintegral_indicator ((measurable_nextCorner p N) hA), ← lintegral_indicator hA]
  rw [lintegral_matrixHaar_blocks p N _
    ((measurable_huaDensity p s (N + 1)).indicator ((measurable_nextCorner p N) hA))]
  apply lintegral_congr
  intro Z
  by_cases hZ : Z ∈ A
  · simp only [Set.indicator_of_mem hZ]
    apply lintegral_congr
    intro v
    exact Set.indicator_of_mem (by simpa using hZ) _
  · simp only [Set.indicator_of_notMem hZ]
    calc
      _ = ∫⁻ _ : CornerFiber p N, (0 : ℝ≥0∞) ∂cornerFiberHaar p N := by
        apply lintegral_congr
        intro v
        exact Set.indicator_of_notMem (by simpa using hZ) _
      _ = 0 := by simp

/-- A precise analytic input sufficient for the consistency statement.
The hypothesis is an equality of evaluated fiber densities, not consistency. -/
theorem finiteHua_consistency_of_fiberDensity {s : ℝ} {N : ℕ}
    (h : ∀ᵐ A ∂matrixHaar p N, cornerFiberDensity p s N A = huaDensity p s N A) :
    (finiteHua p s (N + 1)).map (nextCorner p N) = finiteHua p s N := by
  rw [finiteHua_map_nextCorner_eq_withDensity_fiber]
  exact withDensity_congr_ae h

/-- The exact normalized fiber density, at every fixed previous corner. -/
theorem cornerFiberDensity_eq_huaDensity {s : ℝ} (hs : -1 < s) (N : ℕ) :
    cornerFiberDensity p s N = huaDensity p s N := by
  funext A
  exact cornerFiber_lintegral_huaDensity p hs N A

/-- Adjacent-corner consistency, including the empty-corner boundary case. -/
theorem finiteHua_map_nextCorner {s : ℝ} (hs : -1 < s) (N : ℕ) :
    (finiteHua p s (N + 1)).map (nextCorner p N) = finiteHua p s N := by
  rw [finiteHua_map_nextCorner_eq_withDensity_fiber, cornerFiberDensity_eq_huaDensity p hs]
  rfl

/-- Proposition 1.5, in exactly the source parameter range. -/
theorem finiteHuaConsistency :
    ∀ (s : ℝ), -1 < s → ∀ N : ℕ, 1 ≤ N →
      (finiteHua p s (N + 1)).map (nextCorner p N) = finiteHua p s N := by
  intro s hs N _
  exact finiteHua_map_nextCorner p hs N

end PadicHua
