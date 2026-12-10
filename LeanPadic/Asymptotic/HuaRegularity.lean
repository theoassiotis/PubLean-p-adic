module

public import LeanPadic.Asymptotic.MonotoneLimit
public import LeanPadic.Asymptotic.Boundedness
public import LeanPadic.Asymptotic.Identification
public import LeanPadic.Singular.Interlacing
public import LeanPadic.Infinite.HuaMeasure

/-! Actual regularity and computational limiting spectrum law for infinite Hua
probability measures. Monotone corner coordinates and the proved uniform spectral
bound discharge the regular-map premise of the identification theorem. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The actual monotone corner spectra lie on the selector's proven locus
whenever all their finite exponents share one natural upper bound. -/
theorem boundedMonotoneCorners_of_uniform_spectrum_bound (Z : InfMat p)
    (hbound : ∃ M : ℕ, ∀ N (j : Fin N),
      (singularNumbers p N (corner p N Z)).val j ≤ (M : Exponent)) :
    Z ∈ boundedMonotoneCorners p := by
  refine ⟨fun j => singularNumbers_corner_coordinate_monotone p Z j, ?_⟩
  obtain ⟨M, hM⟩ := hbound
  refine ⟨(M : ℤ), fun j N => ?_⟩
  unfold cornerExponent
  split_ifs with hj
  · exact hM N ⟨j, hj⟩
  · exact bot_le

/-- The proven selector is a regular spectrum map under an almost-sure uniform bound. -/
theorem ae_boundedCornerSpectrum_spec_of_uniform_spectrum_bound
    (μ : Measure (InfMat p))
    (hbound : ∀ᵐ Z ∂μ, ∃ M : ℕ, ∀ N (j : Fin N),
      (singularNumbers p N (corner p N Z)).val j ≤ (M : Exponent)) :
    ∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (boundedCornerSpectrum p Z) ∧
      ∀ j, ∀ᶠ N in atTop, cornerExponent p Z j N = (boundedCornerSpectrum p Z).val j := by
  filter_upwards [hbound] with Z hZ
  exact boundedCornerSpectrum_spec p (boundedMonotoneCorners_of_uniform_spectrum_bound p Z hZ)

/-- Every infinite Hua probability has almost-sure corner-spectrum convergence
for the actual measurable selector; no regularity hypothesis is assumed. -/
theorem infiniteHua_ae_cornerSpectrumConverges {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    ∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (boundedCornerSpectrum p Z) :=
  (ae_boundedCornerSpectrum_spec_of_uniform_spectrum_bound p μ
    (infiniteHua_ae_bounded_spectrum p hs μ hμ)).mono (fun _ h => h.1)

/-- Every actual corner coordinate eventually equals its limiting spectrum coordinate. -/
theorem infiniteHua_ae_cornerExponent_eventually_eq {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    ∀ᵐ Z ∂μ, ∀ j, ∀ᶠ N in atTop,
      cornerExponent p Z j N = (boundedCornerSpectrum p Z).val j :=
  (ae_boundedCornerSpectrum_spec_of_uniform_spectrum_bound p μ
    (infiniteHua_ae_bounded_spectrum p hs μ hμ)).mono (fun _ h => h.2)

/-- Actual infinite Hua measures are concentrated on the regular-matrix locus. -/
theorem infiniteHua_ae_regularMatrices {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    ∀ᵐ Z ∂μ, Z ∈ regularMatrices p := by
  filter_upwards [infiniteHua_ae_cornerSpectrumConverges p hs μ hμ] with Z hZ
  exact ⟨boundedCornerSpectrum p Z, hZ⟩

theorem infiniteHua_regularMatrices_compl {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    μ (regularMatrices p)ᶜ = 0 :=
  ae_iff.mp (infiniteHua_ae_regularMatrices p hs μ hμ)

/-- A measurable regular spectrum map exists for every actual infinite Hua measure. -/
theorem infiniteHua_regularSpectrumMap {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    ∃ S : InfMat p → Delta, Measurable S ∧
      (∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) :=
  ⟨boundedCornerSpectrum p, measurable_boundedCornerSpectrum p,
    infiniteHua_ae_cornerSpectrumConverges p hs μ hμ⟩

/-- The actual limiting corner-spectrum law is equation (8), without an external
regularity or ergodic-decomposition premise. -/
theorem infiniteHua_map_boundedCornerSpectrum {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    μ.map (boundedCornerSpectrum p) = explicitDecomposition p s :=
  infiniteHua_regularMap_eq_explicitDecomposition p hs μ hμ (boundedCornerSpectrum p)
    (measurable_boundedCornerSpectrum p) (infiniteHua_ae_cornerSpectrumConverges p hs μ hμ)

/-- The actual limiting spectrum is a probability measure. -/
theorem infiniteHua_boundedCornerSpectrum_isProbabilityMeasure {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    IsProbabilityMeasure (μ.map (boundedCornerSpectrum p)) := by
  rw [infiniteHua_map_boundedCornerSpectrum p hs μ hμ]
  exact explicitDecomposition_isProbabilityMeasure p hs

/-- The actual limiting spectrum is supported on nonnegative eventually-zero parameters. -/
theorem infiniteHua_boundedCornerSpectrum_support {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    μ.map (boundedCornerSpectrum p) deltaZeroᶜ = 0 := by
  rw [infiniteHua_map_boundedCornerSpectrum p hs μ hμ]
  exact explicitDecomposition_support p s

/-- Literal limiting partition atoms under every actual infinite Hua measure. -/
theorem infiniteHua_boundedCornerSpectrum_partition_atom {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (lam : Partition) :
    μ.map (boundedCornerSpectrum p) {partitionParameter lam} =
      ENNReal.ofReal (partitionWeight p s lam) := by
  rw [infiniteHua_map_boundedCornerSpectrum p hs μ hμ]
  exact explicitDecomposition_singleton p s lam

/-- The canonical infinite Hua probability has almost-sure actual corner convergence. -/
theorem infiniteHuaMeasure_ae_cornerSpectrumConverges (s : ℝ) [hs : Fact (-1 < s)] :
    ∀ᵐ Z ∂infiniteHuaMeasure p s,
      CornerSpectrumConverges p Z (boundedCornerSpectrum p Z) :=
  infiniteHua_ae_cornerSpectrumConverges p hs.out _ (infiniteHuaMeasure_spec p s)

/-- The canonical infinite Hua measure is concentrated on regular matrices. -/
theorem infiniteHuaMeasure_regularMatrices_compl (s : ℝ) [hs : Fact (-1 < s)] :
    infiniteHuaMeasure p s (regularMatrices p)ᶜ = 0 :=
  infiniteHua_regularMatrices_compl p hs.out _ (infiniteHuaMeasure_spec p s)

/-- The actual canonical infinite Hua spectrum has precisely the explicit partition law. -/
theorem infiniteHuaMeasure_map_boundedCornerSpectrum (s : ℝ) [hs : Fact (-1 < s)] :
    (infiniteHuaMeasure p s).map (boundedCornerSpectrum p) = explicitDecomposition p s :=
  infiniteHua_map_boundedCornerSpectrum p hs.out _ (infiniteHuaMeasure_spec p s)

end PadicHua
