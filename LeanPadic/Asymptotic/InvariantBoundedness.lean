module

public import LeanPadic.Infinite.OrbitalMixtureProjection
public import LeanPadic.Asymptotic.HuaRegularity
public import LeanPadic.Infinite.OrbitalScalarBound
public import LeanPadic.Infinite.DecompositionUniqueness

/-! General invariant-spectrum boundedness from an explicit uniform orbital
scalar lower bound. The adapter takes this bound as a hypothesis, supplied by
`exists_uniform_scalar_orbital_tail_lower_bound` in `Infinite.OrbitalScalarBound`. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The tail of one actual entry of an infinite matrix. -/
def scalarEntryTail (M : ℕ) : Set (InfMat p) :=
  {Z | (p : ℝ) ^ M < ‖Z 0 0‖}

/-- A scalar coordinate of any finite probability has a vanishing norm tail. -/
theorem tendsto_measure_scalarEntryTail (μ : Measure (InfMat p)) [IsFiniteMeasure μ] :
    Tendsto (fun M : ℕ => μ (scalarEntryTail p M)) atTop (𝓝 0) := by
  have hmono : Antitone (scalarEntryTail p) := by
    intro M K hMK Z hZ
    exact (pow_le_pow_right₀ (prime_real_one_lt p).le hMK).trans_lt hZ
  have hm (M : ℕ) : MeasurableSet (scalarEntryTail p M) :=
    measurableSet_lt measurable_const (((measurable_pi_apply 0).comp (measurable_pi_apply 0)).norm)
  have hempty : (⋂ M : ℕ, scalarEntryTail p M) = ∅ := by
    ext Z
    simp only [Set.mem_iInter, scalarEntryTail, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have ht : Tendsto (fun M : ℕ => (p : ℝ) ^ M) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (prime_real_one_lt p)
    obtain ⟨M, hM⟩ := (ht.eventually (eventually_ge_atTop ‖Z 0 0‖)).exists
    exact not_lt_of_ge hM (h M)
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := scalarEntryTail p)
    (fun M => (hm M).nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
  simpa only [hempty, measure_empty, Function.comp_def] using h

/-- Integrating the pointwise orbital scalar bound controls a finite spectral tail. -/
theorem finiteInvariant_spectrumTail_mul_le_scalar {N : ℕ}
    (μ : Measure (FinMat p N)) [IsProbabilityMeasure μ]
    (hinv : ∀ B C : IntegralGL p N, μ.map (finiteAction p B C) = μ)
    (M : ℕ) (δ : ℝ≥0∞)
    (hscalar : ∀ k : DeltaN N, (∃ j : Fin N, (M : Exponent) < k.val j) →
      δ ≤ finiteOrbitalMeasure p k
        {Z | (p : ℝ) ^ M < ‖finiteMatrixCorner p 1 Z 0 0‖}) :
    δ * μ {Z | ∃ j : Fin N, (M : Exponent) < (singularNumbers p N Z).val j} ≤
      μ {Z | (p : ℝ) ^ M < ‖finiteMatrixCorner p 1 Z 0 0‖} := by
  let B : Set (DeltaN N) := {k | ∃ j : Fin N, (M : Exponent) < k.val j}
  let A : Set (FinMat p N) := {Z | (p : ℝ) ^ M < ‖finiteMatrixCorner p 1 Z 0 0‖}
  have hB : MeasurableSet B := (Set.to_countable _).measurableSet
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const
      (((measurable_pi_apply 0).comp (measurable_pi_apply 0)).comp
        (continuous_finiteMatrixCorner p 1 N).measurable).norm
  have heq : μ {Z | ∃ j : Fin N, (M : Exponent) < (singularNumbers p N Z).val j} =
      μ.map (singularNumbers p N) B := by
    rw [Measure.map_apply (measurable_singularNumbers p N) hB]
    rfl
  rw [heq, ← lintegral_indicator_const hB δ,
    finiteInvariant_orbital_disintegration_apply p μ hinv A hA]
  apply lintegral_mono
  intro k
  by_cases hk : k ∈ B
  · rw [Set.indicator_of_mem hk]
    exact hscalar k hk
  · rw [Set.indicator_of_notMem hk]
    exact zero_le

/-- Conditional general boundedness adapter. Its only extra input is the
explicit uniform positive scalar probability on every sufficiently large orbit. -/
theorem invariant_ae_bounded_spectrum_of_orbital_scalar_bound
    (μ : Measure (InfMat p)) [IsProbabilityMeasure μ] (hinv : IsInvariant p μ)
    (N₀ : ℕ) (δ : ℝ≥0∞) (hδ : 0 < δ)
    (hscalar : ∀ N : ℕ, max 1 N₀ ≤ N → ∀ k : DeltaN N, ∀ M : ℕ,
      (∃ j : Fin N, (M : Exponent) < k.val j) →
      δ ≤ finiteOrbitalMeasure p k
        {Z | (p : ℝ) ^ M < ‖finiteMatrixCorner p 1 Z 0 0‖}) :
    ∀ᵐ Z ∂μ, ∃ M : ℕ, ∀ N : ℕ, ∀ j : Fin N,
      (singularNumbers p N (corner p N Z)).val j ≤ (M : Exponent) := by
  let c : ℝ≥0∞ := min δ 1
  have hc : 0 < c := lt_min hδ zero_lt_one
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hctop : c ≠ ∞ := ne_top_of_le_ne_top (by simp) (min_le_right δ 1)
  let E : ℕ → ℕ → Set (InfMat p) := fun M N => {Z | ∃ j : Fin N,
    (M : Exponent) < (singularNumbers p N (corner p N Z)).val j}
  have hmono (M : ℕ) : Monotone (E M) := by
    intro N K hNK Z hZ
    obtain ⟨j, hj⟩ := hZ
    exact ⟨j.castLE hNK, hj.trans_le (singularNumbers_corner_mono p Z hNK j)⟩
  have hlarge (M N : ℕ) (hN : max 1 N₀ ≤ N) :
      c * μ (E M N) ≤ μ (scalarEntryTail p M) := by
    have hA : MeasurableSet {Z : FinMat p N |
        (p : ℝ) ^ M < ‖finiteMatrixCorner p 1 Z 0 0‖} :=
      measurableSet_lt measurable_const
        (((measurable_pi_apply 0).comp (measurable_pi_apply 0)).comp
          (continuous_finiteMatrixCorner p 1 N).measurable).norm
    have hB : MeasurableSet {Z : FinMat p N | ∃ j : Fin N,
        (M : Exponent) < (singularNumbers p N Z).val j} :=
      (Set.to_countable {k : DeltaN N | ∃ j, (M : Exponent) < k.val j}).measurableSet.preimage
        (measurable_singularNumbers p N)
    have heqB : μ (E M N) = (μ.map (corner p N))
        {Z | ∃ j : Fin N, (M : Exponent) < (singularNumbers p N Z).val j} := by
      rw [Measure.map_apply (measurable_corner p N) hB]
      rfl
    have heqA : (μ.map (corner p N))
        {Z | (p : ℝ) ^ M < ‖finiteMatrixCorner p 1 Z 0 0‖} = μ (scalarEntryTail p M) := by
      rw [Measure.map_apply (measurable_corner p N) hA]
      congr 1
      ext Z
      have h1N : 1 ≤ N := (Nat.le_max_left 1 N₀).trans hN
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, finiteMatrixCorner_corner p h1N,
        corner, scalarEntryTail, Fin.val_zero]
    rw [heqB, ← heqA]
    apply finiteInvariant_spectrumTail_mul_le_scalar p (μ.map (corner p N))
      (invariant_corner_map_finiteAction p μ hinv N) M c
    intro k hk
    exact (min_le_left δ 1).trans (hscalar N hN k M hk)
  have hbound (M N : ℕ) : μ (E M N) ≤ c⁻¹ * μ (scalarEntryTail p M) := by
    let K := max N (max 1 N₀)
    have hNK : N ≤ K := Nat.le_max_left _ _
    have hK : max 1 N₀ ≤ K := Nat.le_max_right _ _
    have hmul : c * μ (E M N) ≤ μ (scalarEntryTail p M) :=
      (mul_le_mul le_rfl (measure_mono (hmono M hNK)) bot_le bot_le).trans (hlarge M K hK)
    calc
      _ = c⁻¹ * (c * μ (E M N)) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
      _ ≤ _ := mul_le_mul le_rfl hmul bot_le bot_le
  let F : ℕ → Set (InfMat p) := fun M => ⋃ N, E M N
  have hF (M : ℕ) : μ (F M) ≤ c⁻¹ * μ (scalarEntryTail p M) := by
    rw [show F M = ⋃ N, E M N by rfl, (hmono M).measure_iUnion]
    exact iSup_le (hbound M)
  have hlim := ENNReal.Tendsto.const_mul (tendsto_measure_scalarEntryTail p μ)
    (a := c⁻¹) (Or.inr (ENNReal.inv_ne_top.mpr hc0))
  simp only [mul_zero] at hlim
  have hz : μ (⋂ M, F M) = 0 := by
    apply le_antisymm _ zero_le
    apply ge_of_tendsto hlim
    exact Eventually.of_forall (fun M =>
      (measure_mono (Set.iInter_subset F M)).trans (hF M))
  rw [ae_iff]
  have hset : {Z : InfMat p | ¬∃ M : ℕ, ∀ N : ℕ, ∀ j : Fin N,
      (singularNumbers p N (corner p N Z)).val j ≤ (M : Exponent)} = ⋂ M, F M := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, F, Set.mem_iUnion, E,
      not_exists, not_forall, not_le]
  rwa [hset]

/-- The conditional adapter in the projected scalar formulation, with all
integer thresholds as used by the orbital anti-concentration estimate. -/
theorem invariant_ae_bounded_spectrum_of_projected_scalar_bound
    (μ : Measure (InfMat p)) [IsProbabilityMeasure μ] (hinv : IsInvariant p μ)
    (N₀ : ℕ) (δ : ℝ≥0∞) (hδ : 0 < δ)
    (hscalar : ∀ N : ℕ, N₀ ≤ N → ∀ k : DeltaN N, ∀ M : ℤ,
      (∃ j : Fin N, (M : Exponent) < k.val j) →
      δ ≤ projectedFiniteOrbitalMeasure p 1 k {Z | (p : ℝ) ^ M < ‖Z 0 0‖}) :
    ∀ᵐ Z ∂μ, ∃ M : ℕ, ∀ N : ℕ, ∀ j : Fin N,
      (singularNumbers p N (corner p N Z)).val j ≤ (M : Exponent) := by
  apply invariant_ae_bounded_spectrum_of_orbital_scalar_bound p μ hinv N₀ δ hδ
  intro N hN k M hk
  have h := hscalar N ((Nat.le_max_right 1 N₀).trans hN) k (M : ℤ) hk
  have hm : MeasurableSet {Z : FinMat p 1 | (p : ℝ) ^ (M : ℤ) < ‖Z 0 0‖} :=
    measurableSet_lt measurable_const (((measurable_pi_apply 0).comp (measurable_pi_apply 0)).norm)
  rw [projectedFiniteOrbitalMeasure,
    Measure.map_apply (continuous_finiteMatrixCorner p 1 N).measurable hm] at h
  simp only [zpow_natCast] at h
  change δ ≤ finiteOrbitalMeasure p k
    {Z | (p : ℝ) ^ M < ‖finiteMatrixCorner p 1 Z 0 0‖} at h
  exact h

/-- Conditional actual regularity for every invariant probability under the
explicit projected orbital scalar estimate. -/
theorem invariant_ae_cornerSpectrumConverges_of_projected_scalar_bound
    (μ : Measure (InfMat p)) [IsProbabilityMeasure μ] (hinv : IsInvariant p μ)
    (N₀ : ℕ) (δ : ℝ≥0∞) (hδ : 0 < δ)
    (hscalar : ∀ N : ℕ, N₀ ≤ N → ∀ k : DeltaN N, ∀ M : ℤ,
      (∃ j : Fin N, (M : Exponent) < k.val j) →
      δ ≤ projectedFiniteOrbitalMeasure p 1 k {Z | (p : ℝ) ^ M < ‖Z 0 0‖}) :
    ∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (boundedCornerSpectrum p Z) :=
  (ae_boundedCornerSpectrum_spec_of_uniform_spectrum_bound p μ
    (invariant_ae_bounded_spectrum_of_projected_scalar_bound p μ hinv N₀ δ hδ hscalar)).mono
    (fun _ h => h.1)

/-- Every actual invariant probability has almost-sure common bounds for all
singular exponents of all finite corners. The orbital scalar input is proved. -/
theorem invariant_ae_bounded_spectrum (μ : Measure (InfMat p)) [IsProbabilityMeasure μ]
    (hinv : IsInvariant p μ) :
    ∀ᵐ Z ∂μ, ∃ M : ℕ, ∀ N : ℕ, ∀ j : Fin N,
      (singularNumbers p N (corner p N Z)).val j ≤ (M : Exponent) := by
  obtain ⟨N₀, δ, hδ, hscalar⟩ := exists_uniform_scalar_orbital_tail_lower_bound p
  exact invariant_ae_bounded_spectrum_of_projected_scalar_bound p μ hinv N₀ δ hδ hscalar

/-- Every invariant probability has actual almost-sure corner-spectrum limits. -/
theorem invariant_ae_cornerSpectrumConverges (μ : Measure (InfMat p)) [IsProbabilityMeasure μ]
    (hinv : IsInvariant p μ) :
    ∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (boundedCornerSpectrum p Z) :=
  (ae_boundedCornerSpectrum_spec_of_uniform_spectrum_bound p μ
    (invariant_ae_bounded_spectrum p μ hinv)).mono (fun _ h => h.1)

/-- Every coordinate of almost every invariant matrix stabilizes to its actual
limiting corner-spectrum coordinate. -/
theorem invariant_ae_cornerExponent_eventually_eq (μ : Measure (InfMat p)) [IsProbabilityMeasure μ]
    (hinv : IsInvariant p μ) :
    ∀ᵐ Z ∂μ, ∀ j, ∀ᶠ N in atTop,
      cornerExponent p Z j N = (boundedCornerSpectrum p Z).val j :=
  (ae_boundedCornerSpectrum_spec_of_uniform_spectrum_bound p μ
    (invariant_ae_bounded_spectrum p μ hinv)).mono (fun _ h => h.2)

/-- Proposition 2.3 regularity holds for every invariant probability. -/
theorem invariant_regularMatrices_compl (μ : Measure (InfMat p)) [IsProbabilityMeasure μ]
    (hinv : IsInvariant p μ) : μ (regularMatrices p)ᶜ = 0 := by
  apply ae_iff.mp
  filter_upwards [invariant_ae_cornerSpectrumConverges p μ hinv] with Z hZ
  exact ⟨boundedCornerSpectrum p Z, hZ⟩

/-- Actual measurable regular spectrum maps exist for all invariant probabilities. -/
theorem invariant_regularSpectrumMap (μ : Measure (InfMat p)) [IsProbabilityMeasure μ]
    (hinv : IsInvariant p μ) :
    ∃ S : InfMat p → Delta, Measurable S ∧
      (∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) :=
  ⟨boundedCornerSpectrum p, measurable_boundedCornerSpectrum p,
    invariant_ae_cornerSpectrumConverges p μ hinv⟩

/-- The exact Proposition 2.3 statement: regularity, a measurable
actual limit map, and its equality with every existing decomposition measure. -/
theorem invariant_asymptoticDecomposition (μ : Measure (InfMat p)) [IsProbabilityMeasure μ]
    (hinv : IsInvariant p μ) :
    μ (regularMatrices p)ᶜ = 0 ∧
    ∃ S : InfMat p → Delta, Measurable S ∧
      (∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) ∧
      ∀ ν : Measure Delta, IsDecomposition p μ ν → μ.map S = ν := by
  refine ⟨invariant_regularMatrices_compl p μ hinv, boundedCornerSpectrum p,
    measurable_boundedCornerSpectrum p, invariant_ae_cornerSpectrumConverges p μ hinv, ?_⟩
  intro ν hν
  exact isDecomposition_map_boundedCornerSpectrum p μ ν hν

end PadicHua
