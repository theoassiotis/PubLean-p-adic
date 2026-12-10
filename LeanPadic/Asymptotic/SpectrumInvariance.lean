module

public import LeanPadic.Asymptotic.MonotoneLimit
public import LeanPadic.Singular.Interlacing
public import LeanPadic.Infinite.Action
public import LeanPadic.Infinite.OrbitalMeasureAction
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-! Invariance of the actual measurable limiting-spectrum selector. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem singularNumbers_finiteAction {N : ℕ} (B C : IntegralGL p N) (Z : FinMat p N) :
    singularNumbers p N (finiteAction p B C Z) = singularNumbers p N Z := by
  apply singularNumbers_eq_of_witness
  obtain ⟨D, E, hZ⟩ := singularNumbers_spec p N Z
  refine ⟨B * D, E * C⁻¹, ?_⟩
  conv_lhs => rw [finiteAction, hZ]
  simp only [rationalMatrix_mul, Matrix.mul_assoc]

theorem eventually_singularNumbers_corner_action {n : ℕ} (B C : IntegralGL p n)
    (Z : InfMat p) :
    ∀ᶠ N : ℕ in atTop, singularNumbers p N (corner p N (action p B C Z)) =
      singularNumbers p N (corner p N Z) := by
  refine eventually_atTop.mpr ⟨n, ?_⟩
  intro N hN
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [← action_pad p K B C, corner_action, singularNumbers_finiteAction]

theorem boundedMonotoneCorners_of_eventually_singularNumbers_eq
    (Z W : InfMat p)
    (heq : ∀ᶠ N : ℕ in atTop,
      singularNumbers p N (corner p N Z) = singularNumbers p N (corner p N W))
    (hZ : Z ∈ boundedMonotoneCorners p) : W ∈ boundedMonotoneCorners p := by
  refine ⟨fun j => singularNumbers_corner_coordinate_monotone p W j, ?_⟩
  obtain ⟨b, hb⟩ := hZ.2
  obtain ⟨n, hn⟩ := eventually_atTop.mp heq
  refine ⟨b, fun j N => ?_⟩
  let K := max N n
  have hm : cornerExponent p W j N ≤ cornerExponent p W j K :=
    singularNumbers_corner_coordinate_monotone p W j (Nat.le_max_left N n)
  have he : cornerExponent p W j K = cornerExponent p Z j K := by
    unfold cornerExponent
    rw [hn K (Nat.le_max_right N n)]
  exact hm.trans (he.trans_le (hb j K))

theorem boundedCornerSpectrum_eq_of_eventually_singularNumbers_eq
    (Z W : InfMat p)
    (heq : ∀ᶠ N : ℕ in atTop,
      singularNumbers p N (corner p N Z) = singularNumbers p N (corner p N W)) :
    boundedCornerSpectrum p Z = boundedCornerSpectrum p W := by
  have hiff : Z ∈ boundedMonotoneCorners p ↔ W ∈ boundedMonotoneCorners p :=
    ⟨boundedMonotoneCorners_of_eventually_singularNumbers_eq p Z W heq,
      boundedMonotoneCorners_of_eventually_singularNumbers_eq p W Z (heq.mono (fun _ h => h.symm))⟩
  by_cases hZ : Z ∈ boundedMonotoneCorners p
  · have hW := hiff.mp hZ
    apply Subtype.ext
    funext j
    obtain ⟨N, hN, hZeq, hWeq⟩ :=
      (heq.and (((boundedCornerSpectrum_spec p hZ).2 j).and
        ((boundedCornerSpectrum_spec p hW).2 j))).exists
    have he : cornerExponent p Z j N = cornerExponent p W j N := by
      unfold cornerExponent
      rw [hN]
    exact hZeq.symm.trans (he.trans hWeq)
  · have hW : W ∉ boundedMonotoneCorners p := fun h => hZ (hiff.mpr h)
    simp only [boundedCornerSpectrum, dite_eq_right hZ, dite_eq_right hW]

/-- The fixed measurable selector is invariant everywhere, including its
proved bottom extension outside the bounded locus. -/
theorem boundedCornerSpectrum_action {n : ℕ} (B C : IntegralGL p n) (Z : InfMat p) :
    boundedCornerSpectrum p (action p B C Z) = boundedCornerSpectrum p Z :=
  boundedCornerSpectrum_eq_of_eventually_singularNumbers_eq p _ _
    (eventually_singularNumbers_corner_action p B C Z)

theorem boundedCornerSpectrum_preimage_action {n : ℕ} (B C : IntegralGL p n)
    (A : Set Delta) :
    (action p B C) ⁻¹' (boundedCornerSpectrum p ⁻¹' A) = boundedCornerSpectrum p ⁻¹' A := by
  ext Z
  simp only [Set.mem_preimage, boundedCornerSpectrum_action]

instance delta_standardBorel : StandardBorelSpace Delta := by
  have h : MeasurableSet {k : ℕ → Exponent | Antitone k} := by
    simp only [Antitone, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _hij
    exact measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  exact h.standardBorel

/-- Under any ergodic probability, the everywhere invariant spectrum selector
is almost surely constant. This does not identify the original matrix law. -/
theorem isErgodic_exists_spectrum_dirac (μ : Measure (InfMat p)) (hμ : IsErgodic p μ) :
    ∃ k : Delta, μ.map (boundedCornerSpectrum p) = Measure.dirac k := by
  let : IsProbabilityMeasure μ := hμ.1
  let ρ := μ.map (boundedCornerSpectrum p)
  have hρ : IsProbabilityMeasure ρ := inferInstance
  let : IsZeroOneMeasure ρ := by
    constructor
    intro A hA
    change μ.map (boundedCornerSpectrum p) A = 0 ∨
      μ.map (boundedCornerSpectrum p) A = 1
    rw [Measure.map_apply (measurable_boundedCornerSpectrum p) hA]
    have hpre := hA.preimage (measurable_boundedCornerSpectrum p)
    rcases hμ.2.2 _ hpre (fun n B C => boundedCornerSpectrum_preimage_action p B C A) with h | h
    · exact Or.inl h
    · right
      have hsum := measure_add_measure_compl hpre (μ := μ)
      simpa only [h, add_zero, measure_univ] using hsum
  exact IsZeroOneMeasure.exists_eq_dirac

end PadicHua
