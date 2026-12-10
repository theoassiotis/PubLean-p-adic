module

public import LeanPadic.Conventions
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The product noise law is additive Haar probability. This supplies
measure preservation under continuous additive changes of noise coordinates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal NNReal
namespace PadicHua

/-- Probability normalization removes the scalar ambiguity in additive Haar uniqueness. -/
theorem probability_addHaar_eq {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] : μ = ν := by
  have h := Measure.isAddLeftInvariant_eq_smul μ ν
  have hc : μ.addHaarScalarFactor ν = 1 := by
    have hu := congrArg (fun m : Measure G => m Set.univ) h
    have hu' : (μ.addHaarScalarFactor ν : ℝ≥0∞) = 1 := by
      simpa [Measure.smul_apply] using hu.symm
    exact_mod_cast hu'
  rw [hc, one_smul] at h
  exact h

/-- Continuous additive equivalences preserve any second countable Haar probability. -/
theorem probability_addHaar_map_addEquiv {G H : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H] [SecondCountableTopology H]
    (μ : Measure G) (ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (e : G ≃+ H) (he : Continuous e) (hesymm : Continuous e.symm) :
    μ.map e = ν := by
  let : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ he hesymm
  exact probability_addHaar_eq (μ.map e) ν

variable (p : ℕ) [Fact p.Prime]

/-- The normalized measure on the p-adic integers is additive Haar. -/
instance integerHaar_isAddHaarMeasure : (integerHaar p).IsAddHaarMeasure := by
  unfold integerHaar
  infer_instance

/-- Translation of all independent noise coordinates preserves their product law. -/
instance noiseLaw_isAddLeftInvariant : (noiseLaw p).IsAddLeftInvariant := by
  constructor
  intro g
  change (Measure.infinitePi (fun _ : NoiseIndex => integerHaar p)).map
    (fun x i => g i + x i) = Measure.infinitePi (fun _ : NoiseIndex => integerHaar p)
  rw [Measure.infinitePi_map_pi (fun _ : NoiseIndex => integerHaar p)
    (f := fun i x => g i + x) (fun i => measurable_const.add measurable_id)]
  simp only [map_add_left_eq_self]

/-- The actual product noise measure is Haar on the compact additive noise group. -/
instance noiseLaw_isAddHaarMeasure : (noiseLaw p).IsAddHaarMeasure := by
  apply Measure.isAddHaarMeasure_of_isCompact_nonempty_interior (noiseLaw p)
    Set.univ isCompact_univ
  · simp
  · simp
  · simp

/-- Every continuous additive change of the noise coordinates preserves its law. -/
theorem noiseLaw_map_addEquiv (e : Noise p ≃+ Noise p)
    (he : Continuous e) (hesymm : Continuous e.symm) : (noiseLaw p).map e = noiseLaw p :=
  probability_addHaar_map_addEquiv (noiseLaw p) (noiseLaw p) e he hesymm

/-- The same statement packaged as a measure-preserving transformation. -/
theorem noiseLaw_measurePreserving_addEquiv (e : Noise p ≃+ Noise p)
    (he : Continuous e) (hesymm : Continuous e.symm) :
    MeasurePreserving e (noiseLaw p) (noiseLaw p) :=
  ⟨he.measurable, noiseLaw_map_addEquiv p e he hesymm⟩

end PadicHua
