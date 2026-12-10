module

public import LeanPadic.Haar.GammaInvariance

/-! Finite Hua measure invariance under the integral changes of basis.
This does not assert the separate normalization or probability theorem. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

@[simp] theorem huaDensity_finiteAction (s : ℝ) {N : ℕ}
    (B C : IntegralGL p N) (Z : FinMat p N) :
    huaDensity p s N (finiteAction p B C Z) = huaDensity p s N Z := by
  simp only [huaDensity, gamma_finiteAction]

/-- Finite Hua measure is invariant for every real parameter; probability
normalization for admissible parameters remains a separate theorem. -/
theorem finiteHua_map_finiteAction (s : ℝ) {N : ℕ} (B C : IntegralGL p N) :
    (finiteHua p s N).map (finiteAction p B C) = finiteHua p s N := by
  let e := finiteActionAddEquiv p B C
  have he : Continuous e := continuous_finiteAction p B C
  have he' : Continuous e.symm := continuous_finiteAction p B⁻¹ C⁻¹
  let eh : FinMat p N ≃ₜ FinMat p N := ⟨e.toEquiv, he, he'⟩
  have hm : Measurable (finiteAction p B C) := he.measurable
  have hemb : MeasurableEmbedding (finiteAction p B C) := eh.measurableEmbedding
  ext t ht
  rw [Measure.map_apply hm ht]
  change (matrixHaar p N).withDensity (huaDensity p s N)
    ((finiteAction p B C) ⁻¹' t) = (matrixHaar p N).withDensity (huaDensity p s N) t
  rw [withDensity_apply _ (hm ht), withDensity_apply _ ht,
    ← lintegral_indicator (hm ht), ← lintegral_indicator ht]
  calc
    _ = ∫⁻ Z, t.indicator (huaDensity p s N) (finiteAction p B C Z) ∂matrixHaar p N := by
      apply lintegral_congr
      intro Z
      by_cases hZ : finiteAction p B C Z ∈ t
      · rw [Set.indicator_of_mem hZ,
          Set.indicator_of_mem (show Z ∈ (finiteAction p B C) ⁻¹' t from hZ),
          huaDensity_finiteAction]
      · rw [Set.indicator_of_notMem hZ,
          Set.indicator_of_notMem (show Z ∉ (finiteAction p B C) ⁻¹' t from hZ)]
    _ = ∫⁻ Z, t.indicator (huaDensity p s N) Z
        ∂(matrixHaar p N).map (finiteAction p B C) := (hemb.lintegral_map _).symm
    _ = _ := by rw [matrixHaar_map_finiteAction]

end PadicHua
