module

public import LeanPadic.Infinite.Ergodicity
public import LeanPadic.Infinite.DecompositionUniqueness
public import LeanPadic.Asymptotic.SpectrumInvariance
public import LeanPadic.Infinite.FiniteTailContinuity
public import LeanPadic.Infinite.ClassificationTopology
public import LeanPadic.Asymptotic.InvariantDecomposition
public import Mathlib.Topology.Homeomorph.Lemmas

/-! The literal source-law map into ergodic probabilities. The
surjectivity proof identifies an actual decomposition using the invariant
measurable spectrum selector, rather than assuming source classification. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The actual Definition 1.1 law, bundled with its proved probability and ergodicity. -/
def ergodicClassificationMap (k : Delta) :
    {μ : ProbabilityMeasure (InfMat p) // IsErgodic p (μ : Measure (InfMat p))} :=
  ⟨⟨ergodicLaw p k, inferInstance⟩, ergodicLaw_isErgodic p k⟩

@[simp] theorem ergodicClassificationMap_measure (k : Delta) :
    ((ergodicClassificationMap p k).val : Measure (InfMat p)) = ergodicLaw p k := rfl

theorem ergodicClassificationMap_injective : Function.Injective (ergodicClassificationMap p) := by
  intro k l h
  apply ergodicLaw_injective p
  exact congrArg (fun μ : {μ : ProbabilityMeasure (InfMat p) //
    IsErgodic p (μ : Measure (InfMat p))} => (μ.val : Measure (InfMat p))) h

theorem continuous_ergodicClassificationMap : Continuous (ergodicClassificationMap p) := by
  exact (continuous_ergodicLaw p).subtype_mk (fun k => ergodicLaw_isErgodic p k)

/-- An actual decomposition of an ergodic law must reduce to a single prescribed
source parameter. The decomposition premise remains visible in this helper. -/
theorem isErgodic_eq_ergodicLaw_of_decomposition (μ : Measure (InfMat p))
    (hμ : IsErgodic p μ) (ν : Measure Delta) (hν : IsDecomposition p μ ν) :
    ∃ k : Delta, μ = ergodicLaw p k := by
  obtain ⟨k, hk⟩ := isErgodic_exists_spectrum_dirac p μ hμ
  have hmix : μ = ν.bind (ergodicLaw p) := ((isDecomposition_iff_bind p μ ν).mp hν).2
  have hνeq : ν = Measure.dirac k :=
    (isDecomposition_map_boundedCornerSpectrum p μ ν hν).symm.trans hk
  rw [hνeq, Measure.dirac_bind (measurable_ergodicLaw p)] at hmix
  exact ⟨k, hmix⟩

/-- Every ergodic probability is one of the actual source laws. No decomposition
or classification premise remains in this theorem. -/
theorem isErgodic_exists_eq_ergodicLaw (μ : Measure (InfMat p)) (hμ : IsErgodic p μ) :
    ∃ k : Delta, μ = ergodicLaw p k := by
  obtain ⟨ν, hν, _⟩ := invariantDecompositionExistsUnique p μ hμ.1 hμ.2.1
  exact isErgodic_eq_ergodicLaw_of_decomposition p μ hμ ν hν

/-- The actual source parameter of any ergodic law is unique. -/
theorem isErgodic_existsUnique_eq_ergodicLaw (μ : Measure (InfMat p)) (hμ : IsErgodic p μ) :
    ∃! k : Delta, μ = ergodicLaw p k := by
  obtain ⟨k, hk⟩ := isErgodic_exists_eq_ergodicLaw p μ hμ
  refine ⟨k, hk, ?_⟩
  intro l hl
  exact ergodicLaw_injective p (hl.symm.trans hk)

/-- The source-law map has precisely the ergodic probabilities as its range. -/
theorem range_ergodicLaw : Set.range (ergodicLaw p) = {μ | IsErgodic p μ} := by
  ext μ
  constructor
  · rintro ⟨k, rfl⟩
    exact ergodicLaw_isErgodic p k
  · intro hμ
    obtain ⟨k, hk⟩ := isErgodic_exists_eq_ergodicLaw p μ hμ
    exact ⟨k, hk.symm⟩

theorem ergodicClassificationMap_surjective : Function.Surjective (ergodicClassificationMap p) := by
  intro μ
  obtain ⟨k, hk⟩ := isErgodic_exists_eq_ergodicLaw p (μ.val : Measure (InfMat p)) μ.property
  refine ⟨k, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hk.symm

/-- The literal map is a continuous bijection onto the ergodic probability laws. -/
theorem ergodicClassificationMap_bijective : Function.Bijective (ergodicClassificationMap p) :=
  ⟨ergodicClassificationMap_injective p, ergodicClassificationMap_surjective p⟩

/-- The source-law embedding lifts through the ergodic-probability subtype. -/
theorem isEmbedding_ergodicClassificationMap_of_isEmbedding
    (h : Topology.IsEmbedding (Y := ProbabilityMeasure (InfMat p)) (fun k : Delta =>
      (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p)))) :
    Topology.IsEmbedding (ergodicClassificationMap p) := by
  exact Topology.IsEmbedding.of_comp (continuous_ergodicClassificationMap p)
    continuous_subtype_val h

/-- Topological assembly: a genuine embedding of the source-law map yields the
 homeomorphism, with its literal source measure identity. -/
theorem classification_of_isEmbedding
    (h : Topology.IsEmbedding (Y := ProbabilityMeasure (InfMat p)) (fun k : Delta =>
      (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p)))) :
    ∃ f : Delta ≃ₜ {μ : ProbabilityMeasure (InfMat p) // IsErgodic p (μ : Measure (InfMat p))},
      ∀ k : Delta, ((f k).val : Measure (InfMat p)) = ergodicLaw p k := by
  let f := (isEmbedding_ergodicClassificationMap_of_isEmbedding p h).toHomeomorphOfSurjective
    (ergodicClassificationMap_surjective p)
  exact ⟨f, fun _ => rfl⟩

/-- The actual source-law parametrization is a homeomorphism onto all 
ergodic probability measures. Both directions of continuity are proved upstream. -/
def ergodicClassificationHomeomorph :
    Delta ≃ₜ {μ : ProbabilityMeasure (InfMat p) // IsErgodic p (μ : Measure (InfMat p))} :=
  (isEmbedding_ergodicClassificationMap_of_isEmbedding p (isEmbedding_ergodicLaw p)).toHomeomorphOfSurjective
    (ergodicClassificationMap_surjective p)

@[simp] theorem ergodicClassificationHomeomorph_measure (k : Delta) :
    ((ergodicClassificationHomeomorph p k).val : Measure (InfMat p)) = ergodicLaw p k := rfl

/-- Theorem 1.2, with exactly the source-law map and weak topology. -/
theorem classification :
    ∃ f : Delta ≃ₜ {μ : ProbabilityMeasure (InfMat p) // IsErgodic p (μ : Measure (InfMat p))},
      ∀ k : Delta, ((f k).val : Measure (InfMat p)) = ergodicLaw p k :=
  ⟨ergodicClassificationHomeomorph p, ergodicClassificationHomeomorph_measure p⟩

end PadicHua
