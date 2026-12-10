module

public import LeanPadic.Infinite.ErgodicClassification
public import LeanPadic.Infinite.OrbitalConvergence

/-! Actual orbital limits for invariant and ergodic p-adic matrix laws.
This proves the orbital-convergence assertion used in the proof of printed-page
19 Proposition 4.2 directly from the checked source classification, parameter
recovery and actual orbital convergence. The literal regular-support statement
of Proposition 4.2 is proved separately in `Asymptotic.InvariantBoundedness`.
Finite embedded orbitals are invariant under their own finite block only. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The actual compact-GL orbital of an N-corner, embedded by zero padding. -/
def orbitalApproximation (N : ℕ) (Z : InfMat p) : Measure (InfMat p) :=
  paddedFiniteOrbitalMeasure p (singularNumbers p N (corner p N Z))

instance orbitalApproximation_isProbabilityMeasure (N : ℕ) (Z : InfMat p) :
    IsProbabilityMeasure (orbitalApproximation p N Z) := by
  unfold orbitalApproximation
  infer_instance

/-- This measure is the literal actual Haar orbit average of the displayed corner. -/
theorem orbitalApproximation_eq_actual_average (N : ℕ) (Z : InfMat p) :
    orbitalApproximation p N Z =
      (finiteOrbitHaar p N).map (fun BC =>
        finiteMatrixEmbed p N (finiteAction p BC.1 BC.2 (corner p N Z))) := by
  unfold orbitalApproximation paddedFiniteOrbitalMeasure
  rw [← finiteOrbitAverage_eq_orbital p (corner p N Z)]
  unfold finiteOrbitAverage
  rw [Measure.map_map (continuous_finiteMatrixEmbed p N).measurable
    (continuous_finiteAction_bases p (corner p N Z)).measurable]
  rfl

/-- The finite N-orbital is invariant under the action in its own N-block. -/
theorem orbitalApproximation_map_action (N : ℕ) (Z : InfMat p) (B C : IntegralGL p N) :
    (orbitalApproximation p N Z).map (action p B C) = orbitalApproximation p N Z :=
  paddedFiniteOrbitalMeasure_map_action p _ B C

/-- Every regular realization has the actual weak orbital limit prescribed by
its relational corner spectrum. -/
theorem tendsto_orbitalApproximation_of_cornerSpectrumConverges (Z : InfMat p) (k : Delta)
    (hZ : CornerSpectrumConverges p Z k) :
    Tendsto (fun N => (orbitalApproximation p N Z).toProbabilityMeasure) atTop
      (𝓝 (ergodicLaw p k).toProbabilityMeasure) := by
  exact tendsto_paddedFiniteOrbitalMeasure p _ k (hZ.actual_padded_tendsto p)

/-- For every invariant probability, actual corner orbitals converge almost
surely to the source law indexed by its actual measurable corner spectrum. -/
theorem invariant_ae_tendsto_orbitalApproximation (μ : Measure (InfMat p))
    [IsProbabilityMeasure μ] (hinv : IsInvariant p μ) :
    ∀ᵐ Z ∂μ, Tendsto (fun N => (orbitalApproximation p N Z).toProbabilityMeasure) atTop
      (𝓝 (ergodicLaw p (boundedCornerSpectrum p Z)).toProbabilityMeasure) := by
  filter_upwards [invariant_ae_cornerSpectrumConverges p μ hinv] with Z hZ
  exact tendsto_orbitalApproximation_of_cornerSpectrumConverges p Z _ hZ

/-- The actual source law is almost surely the orbital weak limit of its samples. -/
theorem ergodicLaw_ae_tendsto_orbitalApproximation (k : Delta) :
    ∀ᵐ Z ∂ergodicLaw p k, Tendsto (fun N => (orbitalApproximation p N Z).toProbabilityMeasure) atTop
      (𝓝 (ergodicLaw p k).toProbabilityMeasure) := by
  filter_upwards [ergodicLaw_ae_cornerSpectrumConverges_parameter p k] with Z hZ
  exact tendsto_orbitalApproximation_of_cornerSpectrumConverges p Z k hZ

/-- The orbital convergence used in the proof of printed-page 19 Proposition 4.2,
for every ergodic probability, proved without an external ergodic-theorem
or classification premise. The literal proposition is a regular-support assertion. -/
theorem isErgodic_ae_tendsto_orbitalApproximation (μ : Measure (InfMat p)) (hμ : IsErgodic p μ) :
    ∀ᵐ Z ∂μ, Tendsto (fun N => (orbitalApproximation p N Z).toProbabilityMeasure) atTop
      (𝓝 (⟨μ, hμ.1⟩ : ProbabilityMeasure (InfMat p))) := by
  obtain ⟨k, rfl⟩ := isErgodic_exists_eq_ergodicLaw p μ hμ
  exact ergodicLaw_ae_tendsto_orbitalApproximation p k

end PadicHua
