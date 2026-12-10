module

public import LeanPadic.Infinite.OrbitalMixtureProjection
public import LeanPadic.Infinite.Kernel
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! A conditional orbital-limit reduction to the infinite mixture
identity. The convergence premise is explicit; no orbital-limit theorem is
assumed to have been proved by this module. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Testing a corner of the actual source-law mixture. -/
theorem ergodicMixture_corner_lintegral (μ : Measure (InfMat p)) (S : InfMat p → Delta)
    (hS : Measurable S) (L : ℕ) (f : FinMat p L → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X, f X ∂((μ.map S).bind (ergodicLaw p)).map (corner p L)) =
      ∫⁻ Z, ∫⁻ X, f X ∂(ergodicLaw p (S Z)).map (corner p L) ∂μ := by
  have hfc : Measurable (fun Z : InfMat p => f (corner p L Z)) :=
    hf.comp (measurable_corner p L)
  have hi : Measurable (fun k : Delta => ∫⁻ Z, f (corner p L Z) ∂ergodicLaw p k) :=
    (Measure.measurable_lintegral hfc).comp (measurable_ergodicLaw p)
  rw [lintegral_map hf (measurable_corner p L),
    Measure.lintegral_bind (measurable_ergodicLaw p).aemeasurable hfc.aemeasurable,
    lintegral_map hi hS]
  apply lintegral_congr
  intro Z
  exact (lintegral_map hf (measurable_corner p L)).symm

/-- Actual invariant probabilities disintegrate into the source laws whenever
their projected finite orbital probabilities have the indicated almost-sure
weak limits. The orbital convergence assumption remains visibly explicit. -/
theorem isDecomposition_of_projectedOrbital_tendsto (μ : Measure (InfMat p))
    [IsProbabilityMeasure μ] (hinv : IsInvariant p μ) (S : InfMat p → Delta)
    (hS : Measurable S)
    (hconv : ∀ᵐ Z ∂μ, ∀ L : ℕ,
      Tendsto (fun N : ℕ =>
        (projectedFiniteOrbitalMeasure p L
          (singularNumbers p N (corner p N Z))).toProbabilityMeasure) atTop
        (𝓝 (((ergodicLaw p (S Z)).map (corner p L)).toProbabilityMeasure))) :
    IsDecomposition p μ (μ.map S) := by
  apply (isDecomposition_iff_bind p μ (μ.map S)).mpr
  refine ⟨inferInstance, ?_⟩
  apply measure_eq_of_corner_eq p
  intro L hL
  let : HasOuterApproxClosed (FinMat p L) :=
    inferInstanceAs (HasOuterApproxClosed (Fin L → Fin L → ℚ_[p]))
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have hf : Measurable (fun X : FinMat p L => (f X : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  let G : ℕ → InfMat p → ℝ≥0∞ := fun N Z =>
    ∫⁻ X, (f X : ℝ≥0∞) ∂projectedFiniteOrbitalMeasure p L
      (singularNumbers p N (corner p N Z))
  let g : InfMat p → ℝ≥0∞ := fun Z =>
    ∫⁻ X, (f X : ℝ≥0∞) ∂(ergodicLaw p (S Z)).map (corner p L)
  have hmeas (N : ℕ) : Measurable (fun Z : InfMat p =>
      projectedFiniteOrbitalMeasure p L (singularNumbers p N (corner p N Z))) :=
    (measurable_projectedFiniteOrbitalMeasure p L N).comp
      ((measurable_singularNumbers p N).comp (measurable_corner p N))
  have hlim : ∀ᵐ Z ∂μ, Tendsto (fun N => G N Z) atTop (𝓝 (g Z)) := by
    filter_upwards [hconv] with Z hZ
    exact (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp (hZ L)) f
  have hDCT : Tendsto (fun N => ∫⁻ Z, G N Z ∂μ) atTop (𝓝 (∫⁻ Z, g Z ∂μ)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ : InfMat p => edist 0 f)
    · intro N
      exact (Measure.measurable_lintegral hf).comp (hmeas N)
    · intro N
      apply Eventually.of_forall
      intro Z
      simpa only [measure_univ, mul_one] using
        f.lintegral_le_edist_mul (projectedFiniteOrbitalMeasure p L
          (singularNumbers p N (corner p N Z)))
    · simp only [lintegral_const, measure_univ, mul_one]
      exact edist_ne_top _ _
    · exact hlim
  have hfixed (N : ℕ) (hLN : L ≤ N) :
      (∫⁻ Z, G N Z ∂μ) = ∫⁻ X, (f X : ℝ≥0∞) ∂μ.map (corner p L) := by
    symm
    rw [invariant_corner_projectedOrbital_bind p μ hinv hLN,
      Measure.lintegral_bind (hmeas N).aemeasurable hf.aemeasurable]
  have hconstant : Tendsto (fun N => ∫⁻ Z, G N Z ∂μ) atTop
      (𝓝 (∫⁻ X, (f X : ℝ≥0∞) ∂μ.map (corner p L))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop L] with N hN
    exact (hfixed N hN).symm
  calc
    _ = ∫⁻ Z, g Z ∂μ := tendsto_nhds_unique hconstant hDCT
    _ = _ := (ergodicMixture_corner_lintegral p μ S hS L _ hf).symm

end PadicHua
