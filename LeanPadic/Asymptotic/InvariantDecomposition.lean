module

public import LeanPadic.Asymptotic.InvariantBoundedness
public import LeanPadic.Infinite.FiniteSpectrumLaw
public import LeanPadic.Infinite.OrbitalMixture
public import LeanPadic.Infinite.DecompositionUniqueness

/-! The ergodic decomposition for every invariant probability. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- All orbital convergence and regularity inputs are proved upstream. -/
theorem invariant_isDecomposition (μ : Measure (InfMat p))
    [IsProbabilityMeasure μ] (hinv : IsInvariant p μ) :
    IsDecomposition p μ (μ.map (boundedCornerSpectrum p)) := by
  apply isDecomposition_of_projectedOrbital_tendsto p μ hinv
    (boundedCornerSpectrum p) (measurable_boundedCornerSpectrum p)
  filter_upwards [invariant_ae_cornerSpectrumConverges p μ hinv] with Z hZ
  exact tendsto_projectedFiniteOrbitalMeasure_of_corner_convergence p Z _ hZ

/-- The exact Proposition 2.1: every invariant probability has a
unique decomposition into the actual Definition 1.1 ergodic laws. -/
theorem invariantDecompositionExistsUnique (μ : Measure (InfMat p))
    (hprob : IsProbabilityMeasure μ) (hinv : IsInvariant p μ) :
    ∃! ν : Measure Delta, IsDecomposition p μ ν := by
  let : IsProbabilityMeasure μ := hprob
  refine ⟨μ.map (boundedCornerSpectrum p), invariant_isDecomposition p μ hinv, ?_⟩
  intro ν hν
  exact isDecomposition_unique p μ ν (μ.map (boundedCornerSpectrum p)) hν
    (invariant_isDecomposition p μ hinv)

end PadicHua
