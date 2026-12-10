module

public import LeanPadic.Infinite.Kernel
public import LeanPadic.Infinite.ParameterRecovery
public import LeanPadic.Asymptotic.HuaRegularity

/-! Uniqueness of the decomposition measure from actual parameter
recovery. These results prove at most one decomposition, not its existence. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Mapping any actual source-law mixture through the measurable spectrum
selector recovers its mixing measure exactly. No probability assumption is needed. -/
theorem ergodicLaw_bind_map_boundedCornerSpectrum (ν : Measure Delta) :
    (ν.bind (ergodicLaw p)).map (boundedCornerSpectrum p) = ν := by
  rw [Measure.map_bind (measurable_ergodicLaw p).aemeasurable
    (measurable_boundedCornerSpectrum p).aemeasurable]
  simp_rw [ergodicLaw_map_boundedCornerSpectrum p]
  exact Measure.bind_dirac

/-- Every decomposition equals the pushforward by the actual measurable
corner-spectrum selector. All parameter-recovery inputs are proved upstream. -/
theorem isDecomposition_map_boundedCornerSpectrum (μ : Measure (InfMat p))
    (ν : Measure Delta) (h : IsDecomposition p μ ν) :
    μ.map (boundedCornerSpectrum p) = ν := by
  rw [((isDecomposition_iff_bind p μ ν).mp h).2]
  exact ergodicLaw_bind_map_boundedCornerSpectrum p ν

/-- The decomposition measure is unique whenever it exists. -/
theorem isDecomposition_unique (μ : Measure (InfMat p)) (ν ν' : Measure Delta)
    (h : IsDecomposition p μ ν) (h' : IsDecomposition p μ ν') : ν = ν' := by
  exact (isDecomposition_map_boundedCornerSpectrum p μ ν h).symm.trans
    (isDecomposition_map_boundedCornerSpectrum p μ ν' h')

/-- Any decomposition of an infinite Hua measure must have exactly the explicit
partition mixing law. This theorem retains the existence premise visibly. -/
theorem infiniteHua_decomposition_eq_explicitDecomposition {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (ν : Measure Delta)
    (hν : IsDecomposition p μ ν) : ν = explicitDecomposition p s := by
  exact (isDecomposition_map_boundedCornerSpectrum p μ ν hν).symm.trans
    (infiniteHua_map_boundedCornerSpectrum p hs μ hμ)

/-- Uniqueness specialization for the actual canonical infinite Hua measure. -/
theorem infiniteHuaMeasure_decomposition_eq_explicitDecomposition (s : ℝ)
    [hs : Fact (-1 < s)] (ν : Measure Delta)
    (hν : IsDecomposition p (infiniteHuaMeasure p s) ν) :
    ν = explicitDecomposition p s :=
  infiniteHua_decomposition_eq_explicitDecomposition p hs.out _
    (infiniteHuaMeasure_spec p s) ν hν

end PadicHua
