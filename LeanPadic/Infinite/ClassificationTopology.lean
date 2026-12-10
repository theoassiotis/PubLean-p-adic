module

public import LeanPadic.Infinite.ParameterCompactness
public import LeanPadic.Infinite.ParameterLawBoundedness
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! The topology of the actual source probability-law parametrization. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical
namespace PadicHua

/-- Sequential inverse convergence suffices for an embedding when the target
is first countable. This helper carries no source-law assumptions. -/
theorem isEmbedding_of_continuous_injective_seq_inverse {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology Y]
    (f : X → Y) (hf : Continuous f) (hinj : Function.Injective f)
    (hseq : ∀ (u : ℕ → X) (x : X), Tendsto (f ∘ u) atTop (𝓝 (f x)) →
      Tendsto u atTop (𝓝 x)) : Topology.IsEmbedding f := by
  refine ⟨Topology.isInducing_iff_nhds.mpr (fun x => ?_), hinj⟩
  apply le_antisymm
  · exact (map_le_iff_le_comap).mp (hf.tendsto x)
  · change Tendsto id (comap f (𝓝 (f x))) (𝓝 x)
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro u hu
    exact hseq u x (Filter.tendsto_comap_iff.mp hu)

variable (p : ℕ) [Fact p.Prime]

/-- Compact parameter sublevels and global continuity make the actual source-law
image closed whenever weakly convergent source-law sequences have bounded top coordinates.
The boundedness hypothesis is discharged separately in the unconditional result. -/
theorem isClosed_range_ergodicLaw_of_weak_sequence_bounded
    (hbounded : ∀ (K : ℕ → Delta) (μ : ProbabilityMeasure (InfMat p)),
      Tendsto (β := ProbabilityMeasure (InfMat p))
        (fun n => (⟨ergodicLaw p (K n), inferInstance⟩ : ProbabilityMeasure (InfMat p))) atTop (𝓝 μ) →
        ∃ b : ℤ, ∀ᶠ n in atTop, (K n).val 0 ≤ (b : Exponent)) :
    IsClosed (X := ProbabilityMeasure (InfMat p))
      (Set.range (fun k : Delta => (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p)))) := by
  apply IsSeqClosed.isClosed (X := ProbabilityMeasure (InfMat p))
  intro u μ hu hμ
  choose K hK using hu
  have hlaw : Tendsto (β := ProbabilityMeasure (InfMat p))
      (fun n => (⟨ergodicLaw p (K n), inferInstance⟩ : ProbabilityMeasure (InfMat p))) atTop (𝓝 μ) := by
    simpa only [hK] using hμ
  obtain ⟨b, hb⟩ := hbounded K μ hlaw
  obtain ⟨k, _hk, hcluster⟩ := (isCompact_parameterTopSublevel b).exists_mapClusterPt
    (u := K) (f := atTop) (tendsto_principal.mpr hb)
  have hcl := hcluster.continuousAt_comp (Y := ProbabilityMeasure (InfMat p))
    (f := fun l : Delta => (⟨ergodicLaw p l, inferInstance⟩ : ProbabilityMeasure (InfMat p)))
    (continuous_ergodicLaw p).continuousAt
  have heq : (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p)) = μ :=
    eq_of_nhds_neBot (X := ProbabilityMeasure (InfMat p)) (hcl.clusterPt.mono hlaw)
  exact ⟨k, heq⟩

/-- Weak convergence of actual source laws recovers convergence of source parameters,
with no boundedness premise left in the theorem. -/
theorem tendsto_parameter_of_tendsto_ergodicLaw (K : ℕ → Delta) (k : Delta)
    (hlaw : Tendsto (β := ProbabilityMeasure (InfMat p))
      (fun n => (⟨ergodicLaw p (K n), inferInstance⟩ : ProbabilityMeasure (InfMat p)))
      atTop (𝓝 (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p)))) :
    Tendsto K atTop (𝓝 k) := by
  exact tendsto_parameter_of_tendsto_ergodicLaw_of_eventually_bounded p K k
    (exists_eventually_parameterTop_le_of_tendsto_ergodicLaw p K k hlaw) hlaw

/-- The actual source-law map is a topological embedding for the full weak topology. -/
theorem isEmbedding_ergodicLaw :
    Topology.IsEmbedding (Y := ProbabilityMeasure (InfMat p))
      (fun k : Delta => (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p))) := by
  apply isEmbedding_of_continuous_injective_seq_inverse
  · exact continuous_ergodicLaw p
  · exact ergodicProbabilityLaw_injective p
  · intro K k hlaw
    exact tendsto_parameter_of_tendsto_ergodicLaw p K k hlaw

/-- The actual source laws form a closed subset of all probability laws on infinite matrices. -/
theorem isClosed_range_ergodicLaw :
    IsClosed (X := ProbabilityMeasure (InfMat p))
      (Set.range (fun k : Delta => (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p)))) := by
  apply isClosed_range_ergodicLaw_of_weak_sequence_bounded p
  intro K μ hlaw
  obtain ⟨M, hM⟩ := exists_eventually_parameterTop_le_of_tendsto_probabilityMeasure p K μ hlaw
  exact ⟨(M : ℤ), hM⟩

/-- The actual weak source-law parametrization is a closed topological embedding. -/
theorem isClosedEmbedding_ergodicLaw :
    Topology.IsClosedEmbedding (Y := ProbabilityMeasure (InfMat p))
      (fun k : Delta => (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p))) :=
  ⟨isEmbedding_ergodicLaw p, isClosed_range_ergodicLaw p⟩

end PadicHua
