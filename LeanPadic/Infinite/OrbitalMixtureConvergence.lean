module

public import LeanPadic.Infinite.OrbitalMixtureProjection
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Uniform measurable-event bounds imply genuine weak convergence of the
actual projected orbital probabilities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace PadicHua

/-- Uniform additive upper bounds on all measurable events force weak
convergence of probability measures; complements supply the other direction. -/
theorem tendsto_probabilityMeasure_of_uniform_event_bound {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (ρ : ℕ → Measure Ω) (ν : Measure Ω) [∀ N, IsProbabilityMeasure (ρ N)]
    [IsProbabilityMeasure ν]
    (hbound : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop,
      ∀ A : Set Ω, MeasurableSet A → ρ N A ≤ ν A + ε) :
    Tendsto (fun N => (ρ N).toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro A hA
  change limsup (fun N => ρ N A) atTop ≤ ν A
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hbound ε (by exact_mod_cast hε)] with N hN
  exact hN A hA.measurableSet

/-- A two-sided event bound may be passed directly from a coupling estimate. -/
theorem tendsto_probabilityMeasure_of_uniform_event_bounds {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (ρ : ℕ → Measure Ω) (ν : Measure Ω) [∀ N, IsProbabilityMeasure (ρ N)]
    [IsProbabilityMeasure ν]
    (hbound : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop,
      ∀ A : Set Ω, MeasurableSet A → ρ N A ≤ ν A + ε ∧ ν A ≤ ρ N A + ε) :
    Tendsto (fun N => (ρ N).toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure) := by
  apply tendsto_probabilityMeasure_of_uniform_event_bound ρ ν
  intro ε hε
  exact (hbound ε hε).mono (fun N hN A hA => (hN A hA).1)

end PadicHua
