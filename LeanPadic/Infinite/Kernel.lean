module

public import LeanPadic.Infinite.Measurability
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The actual Definition 1.1 laws form a probability kernel. The 
setwise decomposition identity is exactly its mixture-measure identity. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem measurable_ergodicLaw : Measurable (ergodicLaw p) :=
  Measure.measurable_of_measurable_coe _ (ergodicLaw_measurable p)

def ergodicKernel : Kernel Delta (InfMat p) where
  toFun := ergodicLaw p
  measurable' := measurable_ergodicLaw p

@[simp] theorem ergodicKernel_apply (k : Delta) : ergodicKernel p k = ergodicLaw p k := rfl

instance ergodicKernel_isMarkov : IsMarkovKernel (ergodicKernel p) := by
  constructor
  intro k
  exact ergodicLaw_isProbabilityMeasure p k

/-- This is a representation equivalence, not an existence theorem. -/
theorem isDecomposition_iff_bind (μ : Measure (InfMat p)) (ν : Measure Delta) :
    IsDecomposition p μ ν ↔
      IsProbabilityMeasure ν ∧ μ = ν.bind (ergodicLaw p) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    ext A hA
    rw [Measure.bind_apply hA (measurable_ergodicLaw p).aemeasurable]
    exact h.2 A hA
  · rintro ⟨hν, rfl⟩
    exact ⟨hν, fun A hA => Measure.bind_apply hA (measurable_ergodicLaw p).aemeasurable⟩

/-- A probability mixture of the actual random laws is a probability measure. -/
theorem ergodicLaw_bind_isProbabilityMeasure (ν : Measure Delta) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.bind (ergodicLaw p)) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (measurable_ergodicLaw p).aemeasurable]
  simp

theorem isDecomposition_isProbabilityMeasure (μ : Measure (InfMat p)) (ν : Measure Delta)
    (h : IsDecomposition p μ ν) : IsProbabilityMeasure μ := by
  obtain ⟨hν, hμ⟩ := (isDecomposition_iff_bind p μ ν).mp h
  let : IsProbabilityMeasure ν := hν
  rw [hμ]
  exact ergodicLaw_bind_isProbabilityMeasure p ν

/-- The setwise identity implies the source nonnegative Borel test-function
identity for every test function, not only cylinder indicators. -/
theorem isDecomposition_lintegral (μ : Measure (InfMat p)) (ν : Measure Delta)
    (h : IsDecomposition p μ ν) (f : InfMat p → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ Z, f Z ∂μ = ∫⁻ k, ∫⁻ Z, f Z ∂ergodicLaw p k ∂ν := by
  rw [((isDecomposition_iff_bind p μ ν).mp h).2]
  exact Measure.lintegral_bind (measurable_ergodicLaw p).aemeasurable hf.aemeasurable

end PadicHua
