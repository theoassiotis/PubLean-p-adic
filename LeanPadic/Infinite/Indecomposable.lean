module

public import LeanPadic.Infinite.ErgodicClassification
public import Mathlib.Probability.ConditionalProbability

/-! The equivalence of the invariant-event ergodicity predicate and
real convex indecomposability among invariant probability measures. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Convex indecomposability among invariant probability measures, with every
nontrivial real convex coefficient quantified explicitly. -/
def IsIndecomposable (μ : Measure (InfMat p)) : Prop :=
  IsProbabilityMeasure μ ∧ IsInvariant p μ ∧
    ∀ t : ℝ, 0 < t → t < 1 → ∀ μ1 μ2 : Measure (InfMat p),
      IsProbabilityMeasure μ1 → IsInvariant p μ1 →
      IsProbabilityMeasure μ2 → IsInvariant p μ2 →
      μ = ENNReal.ofReal t • μ1 + ENNReal.ofReal (1 - t) • μ2 → μ1 = μ ∧ μ2 = μ

/-- Restricting an invariant law to an exactly invariant measurable event preserves invariance. -/
theorem isInvariant_restrict_of_invariant_event (μ : Measure (InfMat p))
    (hinv : IsInvariant p μ) (A : Set (InfMat p)) (hA : MeasurableSet A)
    (hAi : ∀ N : ℕ, ∀ B C : IntegralGL p N, (action p B C) ⁻¹' A = A) :
    IsInvariant p (μ.restrict A) := by
  intro N B C
  have h := Measure.restrict_map (μ := μ) (measurable_action p B C) hA
  rw [hinv N B C, hAi N B C] at h
  exact h.symm

/-- Scaling an invariant law by any nonnegative extended-real constant preserves invariance. -/
theorem isInvariant_smul (μ : Measure (InfMat p)) (hinv : IsInvariant p μ) (a : ℝ≥0∞) :
    IsInvariant p (a • μ) := by
  intro N B C
  rw [Measure.map_smul _ (measurable_action p B C).aemeasurable, hinv N B C]

/-- A probability concentrated at one point is the actual Dirac measure there. -/
theorem probability_eq_dirac_of_compl_singleton_null {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν : Measure X) [IsProbabilityMeasure ν] (x : X)
    (hν : ν ({x}ᶜ) = 0) : ν = Measure.dirac x := by
  have hae : (fun y : X => y) =ᵐ[ν] (fun _ => x) := by
    rw [Filter.EventuallyEq, ae_iff]
    exact hν
  have h : ν.map id = ν.map (fun _ => x) := Measure.map_congr hae
  simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul] using h

/-- Any nontrivial invariant measurable event gives a literal real convex
split into its two normalized restriction probabilities. -/
theorem invariant_event_real_convex_split (μ : Measure (InfMat p)) [IsProbabilityMeasure μ]
    (hinv : IsInvariant p μ) (A : Set (InfMat p)) (hA : MeasurableSet A)
    (hAi : ∀ N : ℕ, ∀ B C : IntegralGL p N, (action p B C) ⁻¹' A = A)
    (hA0 : μ A ≠ 0) (hAc0 : μ Aᶜ ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ IsProbabilityMeasure μ[|A] ∧ IsInvariant p μ[|A] ∧
      IsProbabilityMeasure μ[|Aᶜ] ∧ IsInvariant p μ[|Aᶜ] ∧
      μ = ENNReal.ofReal t • μ[|A] + ENNReal.ofReal (1 - t) • μ[|Aᶜ] := by
  have hAtop : μ A ≠ ⊤ := measure_ne_top μ A
  have hActop : μ Aᶜ ≠ ⊤ := measure_ne_top μ Aᶜ
  have hlt : μ A < 1 := by
    apply lt_of_le_of_ne prob_le_one
    intro heq
    apply hAc0
    rw [measure_compl hA hAtop, measure_univ, ← heq, tsub_self]
  let t := (μ A).toReal
  have ht0 : 0 < t := ENNReal.toReal_pos hA0 hAtop
  have ht1 : t < 1 := by
    simpa only [t, ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hAtop ENNReal.one_ne_top).mpr hlt
  have hAiC : ∀ N : ℕ, ∀ B C : IntegralGL p N, (action p B C) ⁻¹' Aᶜ = Aᶜ := by
    intro N B C
    rw [Set.preimage_compl, hAi N B C]
  have hcoef : ENNReal.ofReal t = μ A := ENNReal.ofReal_toReal hAtop
  have hcoefC : ENNReal.ofReal (1 - t) = μ Aᶜ := by
    rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one, hcoef,
      measure_compl hA hAtop, measure_univ]
  refine ⟨t, ht0, ht1, cond_isProbabilityMeasure hA0, ?_, cond_isProbabilityMeasure hAc0, ?_, ?_⟩
  · exact isInvariant_smul p _ (isInvariant_restrict_of_invariant_event p μ hinv A hA hAi) _
  · exact isInvariant_smul p _ (isInvariant_restrict_of_invariant_event p μ hinv Aᶜ hA.compl hAiC) _
  · rw [hcoef, hcoefC, ProbabilityTheory.cond, ProbabilityTheory.cond, smul_smul, smul_smul,
      ENNReal.mul_inv_cancel hA0 hAtop, ENNReal.mul_inv_cancel hAc0 hActop,
      one_smul, one_smul]
    exact (Measure.restrict_add_restrict_compl hA).symm

/-- Real convex indecomposability implies the pointwise invariant-event ergodicity. -/
theorem IsIndecomposable.isErgodic (μ : Measure (InfMat p)) (hμ : IsIndecomposable p μ) :
    IsErgodic p μ := by
  let : IsProbabilityMeasure μ := hμ.1
  refine ⟨hμ.1, hμ.2.1, ?_⟩
  intro A hA hAi
  by_cases hA0 : μ A = 0
  · exact Or.inl hA0
  · by_cases hAc0 : μ Aᶜ = 0
    · exact Or.inr hAc0
    · obtain ⟨t, ht0, ht1, hp1, hi1, hp2, hi2, hsplit⟩ :=
        invariant_event_real_convex_split p μ hμ.2.1 A hA hAi hA0 hAc0
      have heq := (hμ.2.2 t ht0 ht1 μ[|A] μ[|Aᶜ] hp1 hi1 hp2 hi2 hsplit).1
      have hself := congrArg (fun ν : Measure (InfMat p) => ν A) heq
      rw [cond_apply_self hA0 (measure_ne_top μ A)] at hself
      have hcompl : μ Aᶜ = 0 := by
        rw [measure_compl hA (measure_ne_top μ A), measure_univ, ← hself, tsub_self]
      exact False.elim (hAc0 hcompl)

/-- Positive real convex components of a Dirac probability are both that Dirac probability. -/
theorem probability_components_eq_dirac_of_convex_eq_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν1 ν2 : Measure X) [IsProbabilityMeasure ν1]
    [IsProbabilityMeasure ν2] (x : X) (a b : ℝ≥0∞) (ha : 0 < a) (hb : 0 < b)
    (h : Measure.dirac x = a • ν1 + b • ν2) : ν1 = Measure.dirac x ∧ ν2 = Measure.dirac x := by
  have hc := congrArg (fun ν : Measure X => ν ({x}ᶜ)) h
  have hz : a * ν1 ({x}ᶜ) + b * ν2 ({x}ᶜ) = 0 := by
    simpa [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton x).compl] using hc.symm
  have h1 : ν1 ({x}ᶜ) = 0 := (mul_eq_zero.mp (add_eq_zero.mp hz).1).resolve_left ha.ne'
  have h2 : ν2 ({x}ᶜ) = 0 := (mul_eq_zero.mp (add_eq_zero.mp hz).2).resolve_left hb.ne'
  exact ⟨probability_eq_dirac_of_compl_singleton_null ν1 x h1,
    probability_eq_dirac_of_compl_singleton_null ν2 x h2⟩

/-- An invariant probability whose actual spectrum selector is concentrated at k
is exactly the actual source law at k. -/
theorem invariant_eq_ergodicLaw_of_selector_dirac (μ : Measure (InfMat p))
    [IsProbabilityMeasure μ] (hinv : IsInvariant p μ) (k : Delta)
    (hsel : μ.map (boundedCornerSpectrum p) = Measure.dirac k) : μ = ergodicLaw p k := by
  have hmix := ((isDecomposition_iff_bind p μ _).mp (invariant_isDecomposition p μ hinv)).2
  rwa [hsel, Measure.dirac_bind (measurable_ergodicLaw p)] at hmix

/-- The invariant-event ergodicity predicate implies real convex
indecomposability among invariant probability measures. -/
theorem IsErgodic.isIndecomposable (μ : Measure (InfMat p)) (hμ : IsErgodic p μ) :
    IsIndecomposable p μ := by
  obtain ⟨k, hk⟩ := isErgodic_exists_eq_ergodicLaw p μ hμ
  refine ⟨hμ.1, hμ.2.1, fun t ht0 ht1 μ1 μ2 hp1 hi1 hp2 hi2 hsplit => ?_⟩
  let : IsProbabilityMeasure μ1 := hp1
  let : IsProbabilityMeasure μ2 := hp2
  have hsel : μ.map (boundedCornerSpectrum p) = Measure.dirac k := by
    rw [hk, ergodicLaw_map_boundedCornerSpectrum]
  have hpush := congrArg (fun ν : Measure (InfMat p) => ν.map (boundedCornerSpectrum p)) hsplit
  rw [hsel, Measure.map_add _ _ (measurable_boundedCornerSpectrum p),
    Measure.map_smul _ (measurable_boundedCornerSpectrum p).aemeasurable,
    Measure.map_smul _ (measurable_boundedCornerSpectrum p).aemeasurable] at hpush
  have hcomponents := probability_components_eq_dirac_of_convex_eq_dirac
    (μ1.map (boundedCornerSpectrum p)) (μ2.map (boundedCornerSpectrum p)) k
    (ENNReal.ofReal t) (ENNReal.ofReal (1 - t)) (ENNReal.ofReal_pos.mpr ht0)
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)) hpush
  exact ⟨(invariant_eq_ergodicLaw_of_selector_dirac p μ1 hi1 k hcomponents.1).trans hk.symm,
    (invariant_eq_ergodicLaw_of_selector_dirac p μ2 hi2 k hcomponents.2).trans hk.symm⟩

/-- The source §1.2 equivalence of invariant-event ergodicity and convex indecomposability. -/
theorem isErgodic_iff_isIndecomposable (μ : Measure (InfMat p)) :
    IsErgodic p μ ↔ IsIndecomposable p μ :=
  ⟨IsErgodic.isIndecomposable p μ, IsIndecomposable.isErgodic p μ⟩

end PadicHua
