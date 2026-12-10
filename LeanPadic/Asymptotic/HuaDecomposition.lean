module

public import LeanPadic.Asymptotic.HuaRegularity
public import LeanPadic.Infinite.DecompositionUniqueness
public import LeanPadic.Infinite.OrbitalMixture
public import LeanPadic.Infinite.PartitionOrbitalLimit

/-! The actual infinite Hua ergodic decomposition and the complete 
Theorem 1.8, using the proved partition orbital limits. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The orbital convergence premise is discharged for every actual infinite
Hua probability by its proved regular spectrum and Delta0 support. -/
theorem infiniteHua_isDecomposition {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    IsDecomposition p μ (explicitDecomposition p s) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hsupport : ∀ᵐ k ∂μ.map (boundedCornerSpectrum p), k ∈ deltaZero := by
    exact ae_iff.mpr (infiniteHua_boundedCornerSpectrum_support p hs μ hμ)
  have hsource : ∀ᵐ Z ∂μ, boundedCornerSpectrum p Z ∈ deltaZero :=
    (ae_map_iff (measurable_boundedCornerSpectrum p).aemeasurable
      (deltaZero_measurableSet)).mp hsupport
  have hconv : ∀ᵐ Z ∂μ, ∀ L : ℕ,
      Tendsto (fun N : ℕ => (projectedFiniteOrbitalMeasure p L
        (singularNumbers p N (corner p N Z))).toProbabilityMeasure) atTop
        (𝓝 (((ergodicLaw p (boundedCornerSpectrum p Z)).map (corner p L)).toProbabilityMeasure)) := by
    filter_upwards [infiniteHua_ae_cornerSpectrumConverges p hs μ hμ, hsource]
      with Z hZ hpart
    rw [← range_partitionParameter] at hpart
    obtain ⟨lam, hlam⟩ := hpart
    rw [← hlam] at hZ ⊢
    exact tendsto_projectedFiniteOrbitalMeasure_of_partition_corner_convergence p Z lam hZ
  have hdec := isDecomposition_of_projectedOrbital_tendsto p μ
    (infiniteHua_invariant p s μ hμ) (boundedCornerSpectrum p)
    (measurable_boundedCornerSpectrum p) hconv
  rwa [infiniteHua_map_boundedCornerSpectrum p hs μ hμ] at hdec

/-- Proposition 1.6 for the actual Hua measures: existence and uniqueness. -/
theorem decompositionExistsUnique (s : ℝ) (μ : Measure (InfMat p))
    (hs : -1 < s) (hμ : IsInfiniteHua p s μ) :
    ∃! ν : Measure Delta, IsDecomposition p μ ν := by
  refine ⟨explicitDecomposition p s, infiniteHua_isDecomposition p hs μ hμ, ?_⟩
  intro ν hν
  exact infiniteHua_decomposition_eq_explicitDecomposition p hs μ hμ ν hν

/-- The exact end-to-end Theorem 1.8, with no classification,
orbital-convergence, normalization, or decomposition premise. -/
theorem theorem18 (s : ℝ) (hs : -1 < s) :
    ∃ μ : Measure (InfMat p),
      IsInfiniteHua p s μ ∧ IsInvariant p μ ∧
      IsDecomposition p μ (explicitDecomposition p s) ∧
      (∀ ν : Measure Delta, IsDecomposition p μ ν → ν = explicitDecomposition p s) ∧
      explicitDecomposition p s deltaZeroᶜ = 0 ∧
      (∀ lam : Partition, explicitDecomposition p s {partitionParameter lam} =
        ENNReal.ofReal (partitionWeight p s lam)) ∧
      IsProbabilityMeasure (partitionLaw p s) ∧
      ∀ (n : ℕ) (x : Fin (n + 1) → ℕ),
        partitionLaw p s {lam | ∀ i : Fin (n + 1), columnLength lam i.val = x i} =
          ENNReal.ofReal (initialWeight p s (x 0) *
            ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) := by
  let : Fact (-1 < s) := ⟨hs⟩
  let μ := infiniteHuaMeasure p s
  have hμ : IsInfiniteHua p s μ := infiniteHuaMeasure_spec p s
  exact ⟨μ, hμ, infiniteHua_invariant p s μ hμ,
    infiniteHua_isDecomposition p hs μ hμ,
    fun ν hν => infiniteHua_decomposition_eq_explicitDecomposition p hs μ hμ ν hν,
    explicitDecomposition_support p s, explicitDecomposition_singleton p s,
    partitionLaw_isProbabilityMeasure p hs, partitionLaw_cylinder p hs⟩

end PadicHua
