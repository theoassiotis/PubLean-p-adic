module

public import LeanPadic.Infinite.ParameterRecovery
public import LeanPadic.Infinite.FiniteTailContinuity
public import Mathlib.Topology.Order.Compact

/-! Compact upper parameter sublevels and the bounded inverse-continuity criterion. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical
namespace PadicHua

/-- Bound the top coordinate of an antitone source parameter. -/
def parameterTopSublevel (b : ℤ) : Set Delta := {k | k.val 0 ≤ (b : Exponent)}

/-- A lower-compactified integer upper interval is compact. -/
theorem isCompact_exponent_Iic (b : ℤ) : IsCompact (Set.Iic (b : Exponent)) := by
  simpa only [Set.Icc_bot] using
    (isCompact_Icc : IsCompact (Set.Icc (⊥ : Exponent) (b : Exponent)))

/-- Antitone parameter tuples with a fixed integer upper bound form a compact set. -/
theorem isCompact_parameterTopSublevel (b : ℤ) : IsCompact (parameterTopSublevel b) := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have hproduct : IsCompact {f : ℕ → Exponent | ∀ j, f j ∈ Set.Iic (b : Exponent)} :=
    isCompact_pi_infinite (fun _ => isCompact_exponent_Iic b)
  have hclosed : IsClosed {f : ℕ → Exponent | Antitone f} := isClosed_antitone
  have hcompact := hproduct.inter_right hclosed
  convert hcompact using 1
  ext f
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨fun j => (k.property (Nat.zero_le j)).trans hk, k.property⟩
  · rintro ⟨hbound, hanti⟩
    exact ⟨⟨f, hanti⟩, hbound 0, rfl⟩

variable (p : ℕ) [Fact p.Prime]

/-- The actual bundled source-law map is injective. -/
theorem ergodicProbabilityLaw_injective : Function.Injective
    (fun k : Delta => (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p))) := by
  intro k l h
  apply ergodicLaw_injective p
  exact congrArg (fun μ : ProbabilityMeasure (InfMat p) => (μ : Measure (InfMat p))) h

/-- On every compact parameter sublevel, the actual source-law map is a closed embedding. -/
theorem isClosedEmbedding_ergodicLaw_parameterTopSublevel (b : ℤ) :
    Topology.IsClosedEmbedding (Y := ProbabilityMeasure (InfMat p))
      (fun k : parameterTopSublevel b =>
        (⟨ergodicLaw p k.val, inferInstance⟩ : ProbabilityMeasure (InfMat p))) := by
  let : CompactSpace (parameterTopSublevel b) := isCompact_iff_compactSpace.mp (isCompact_parameterTopSublevel b)
  apply Continuous.isClosedEmbedding
  · exact (continuous_ergodicLaw p).comp continuous_subtype_val
  · intro k l h
    apply Subtype.ext
    exact ergodicProbabilityLaw_injective p h

/-- An eventual common integer upper bound on source parameters turns weak
convergence of their actual laws into convergence of the parameters themselves.
The upper-bound premise remains explicit in this intermediate criterion. -/
theorem tendsto_parameter_of_tendsto_ergodicLaw_of_bounded (K : ℕ → Delta) (k : Delta) (b : ℤ)
    (hbound : ∀ᶠ n in atTop, (K n).val 0 ≤ (b : Exponent))
    (hlaw : Tendsto (β := ProbabilityMeasure (InfMat p))
      (fun n => (⟨ergodicLaw p (K n), inferInstance⟩ : ProbabilityMeasure (InfMat p)))
      atTop (𝓝 (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p)))) :
    Tendsto K atTop (𝓝 k) := by
  apply (isCompact_parameterTopSublevel b).tendsto_nhds_of_unique_mapClusterPt hbound
  intro l _hl hcluster
  have hcl := hcluster.continuousAt_comp (Y := ProbabilityMeasure (InfMat p))
    (f := fun l : Delta => (⟨ergodicLaw p l, inferInstance⟩ : ProbabilityMeasure (InfMat p)))
    (continuous_ergodicLaw p).continuousAt
  have heq : (⟨ergodicLaw p l, inferInstance⟩ : ProbabilityMeasure (InfMat p)) =
      (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p)) :=
    eq_of_nhds_neBot (X := ProbabilityMeasure (InfMat p)) (hcl.clusterPt.mono hlaw)
  exact ergodicProbabilityLaw_injective p heq

/-- Existential-bound form for combining the inverse criterion with a separate
weak-convergence-to-parameter-boundedness theorem. -/
theorem tendsto_parameter_of_tendsto_ergodicLaw_of_eventually_bounded (K : ℕ → Delta) (k : Delta)
    (hbound : ∃ b : ℤ, ∀ᶠ n in atTop, (K n).val 0 ≤ (b : Exponent))
    (hlaw : Tendsto (β := ProbabilityMeasure (InfMat p))
      (fun n => (⟨ergodicLaw p (K n), inferInstance⟩ : ProbabilityMeasure (InfMat p)))
      atTop (𝓝 (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p)))) :
    Tendsto K atTop (𝓝 k) := by
  obtain ⟨b, hb⟩ := hbound
  exact tendsto_parameter_of_tendsto_ergodicLaw_of_bounded p K k b hb hlaw

end PadicHua
