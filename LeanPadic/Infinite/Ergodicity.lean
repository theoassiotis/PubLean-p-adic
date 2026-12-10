module

public import LeanPadic.Infinite.ProductZeroOne
public import LeanPadic.Infinite.BlockSwap
public import LeanPadic.Infinite.NoiseAction

/-! The actual Definition 1.1 measures are ergodic under the action.
This proves the forward ergodicity assertion in Theorem 1.2 of
arXiv:2009.04762v2, without a classification or uniqueness assertion. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- An invariant measurable matrix event has probability zero or one under each source law. -/
theorem ergodicLaw_invariant_event_zero_one (k : Delta) (A : Set (InfMat p))
    (hA : MeasurableSet A)
    (hinv : ∀ (N : ℕ) (B C : IntegralGL p N), (action p B C) ⁻¹' A = A) :
    ergodicLaw p k A = 0 ∨ ergodicLaw p k A = 1 := by
  rw [ergodicLaw, Measure.map_apply (randomEntry_measurable p k) hA]
  exact infinitePi_zero_one_of_displacing_permutations (integerHaar p)
    (hA.preimage (randomEntry_measurable p k))
    (fun F => invariant_event_blockSwap p k A hinv F)

/-- Every actual Definition 1.1 law satisfies the complete ergodicity predicate. -/
theorem ergodicLaw_isErgodic (k : Delta) : IsErgodic p (ergodicLaw p k) := by
  refine ⟨inferInstance, ergodicLaw_isInvariant p k, ?_⟩
  intro A hA hinv
  obtain hzero | hone := ergodicLaw_invariant_event_zero_one p k A hA hinv
  · exact Or.inl hzero
  · right
    rw [measure_compl hA (measure_ne_top (ergodicLaw p k) A), measure_univ, hone,
      tsub_self]

end PadicHua
