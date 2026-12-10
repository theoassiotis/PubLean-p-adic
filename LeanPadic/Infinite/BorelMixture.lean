module

public import LeanPadic.Infinite.Kernel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Borel test-function formulations of the setwise ergodic mixture
identity in Proposition 1.6 of arXiv:2009.04762v2. These are representation
adapters and do not assert classification or existence of a decomposition. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal

namespace PadicHua

variable (p : ℕ) [Fact p.Prime]

/-- The setwise decomposition identity implies the genuine Bochner mixture
identity for every integrable test function, without an extra kernel assumption. -/
theorem isDecomposition_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (InfMat p)) (ν : Measure Delta) (h : IsDecomposition p μ ν)
    (f : InfMat p → E) (hf : Integrable f μ) :
    (∫ Z, f Z ∂μ) = ∫ k, ∫ Z, f Z ∂ergodicLaw p k ∂ν := by
  have hμ : μ = (ergodicKernel p) ∘ₘ ν := ((isDecomposition_iff_bind p μ ν).mp h).2
  rw [hμ] at hf ⊢
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.const_apply, ergodicKernel_apply] using Kernel.integral_comp hf

/-- Every bounded Borel real test is integrable under a decomposed law and
satisfies the source real-valued test-function identity. -/
theorem isDecomposition_boundedBorel (μ : Measure (InfMat p)) (ν : Measure Delta)
    (h : IsDecomposition p μ ν) (f : InfMat p → ℝ) (hf : Measurable f)
    (hbound : ∃ C : ℝ, ∀ Z, ‖f Z‖ ≤ C) :
    (∫ Z, f Z ∂μ) = ∫ k, ∫ Z, f Z ∂ergodicLaw p k ∂ν := by
  let : IsProbabilityMeasure μ := isDecomposition_isProbabilityMeasure p μ ν h
  obtain ⟨C, hC⟩ := hbound
  apply isDecomposition_integral p μ ν h f
  exact (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)

/-- Bounded Borel real tests determine the setwise decomposition.
The constant test forces the matrix law to have mass one; bounded indicators
then recover all measurable sets. No a priori finiteness of `μ` is needed. -/
theorem isDecomposition_iff_boundedBorel (μ : Measure (InfMat p)) (ν : Measure Delta) :
    IsDecomposition p μ ν ↔ IsProbabilityMeasure ν ∧
      ∀ f : InfMat p → ℝ, Measurable f →
        (∃ C : ℝ, ∀ Z, ‖f Z‖ ≤ C) →
        (∫ Z, f Z ∂μ) = ∫ k, ∫ Z, f Z ∂ergodicLaw p k ∂ν := by
  constructor
  · intro h
    exact ⟨h.1, fun f hf hb => isDecomposition_boundedBorel p μ ν h f hf hb⟩
  · rintro ⟨hν, htest⟩
    let : IsProbabilityMeasure ν := hν
    have hone := htest (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩
    have hμreal : μ.real Set.univ = 1 := by simpa using hone
    let : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.mpr hμreal
    let ρ := ν.bind (ergodicLaw p)
    have hρ : IsDecomposition p ρ ν := (isDecomposition_iff_bind p ρ ν).mpr ⟨hν, rfl⟩
    let : IsProbabilityMeasure ρ := isDecomposition_isProbabilityMeasure p ρ ν hρ
    have hμρ : μ = ρ := by
      apply Measure.ext
      intro A hA
      have hf : Measurable (A.indicator (fun _ : InfMat p => (1 : ℝ))) :=
        measurable_const.indicator hA
      have hbound : ∃ C : ℝ, ∀ Z : InfMat p, ‖A.indicator (fun _ => (1 : ℝ)) Z‖ ≤ C := by
        refine ⟨1, fun Z => ?_⟩
        by_cases hZ : Z ∈ A <;> simp [hZ]
      have htestA := htest (A.indicator (fun _ => (1 : ℝ))) hf hbound
      have hmixA := isDecomposition_boundedBorel p ρ ν hρ
        (A.indicator (fun _ => (1 : ℝ))) hf hbound
      have hreal : μ.real A = ρ.real A := by
        have heq := htestA.trans hmixA.symm
        change (∫ Z, A.indicator (1 : InfMat p → ℝ) Z ∂μ) =
          (∫ Z, A.indicator (1 : InfMat p → ℝ) Z ∂ρ) at heq
        rw [integral_indicator_one hA, integral_indicator_one hA] at heq
        exact heq
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) (measure_ne_top ρ A)).mp hreal
    rw [hμρ]
    exact hρ

end PadicHua
