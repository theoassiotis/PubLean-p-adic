module

public import LeanPadic.Asymptotic.InvariantBoundedness
public import LeanPadic.Infinite.Ergodicity
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Scalar anti-concentration forces eventual parameter bounds along weakly
convergent sequences of the actual source probability laws. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Integer-threshold scalar event under an infinite matrix law. -/
def sourceScalarTail (M : ℤ) : Set (InfMat p) := {Z | (p : ℝ) ^ M < ‖Z 0 0‖}

/-- Integrating a projected scalar lower bound on finite orbits. -/
theorem finiteInvariant_integer_spectrumTail_mul_le_scalar {N : ℕ}
    (μ : Measure (FinMat p N)) [IsProbabilityMeasure μ]
    (hinv : ∀ B C : IntegralGL p N, μ.map (finiteAction p B C) = μ)
    (M : ℤ) (δ : ℝ≥0∞)
    (hscalar : ∀ k : DeltaN N, (∃ j : Fin N, (M : Exponent) < k.val j) →
      δ ≤ projectedFiniteOrbitalMeasure p 1 k {Z | (p : ℝ) ^ M < ‖Z 0 0‖}) :
    δ * μ {Z | ∃ j : Fin N, (M : Exponent) < (singularNumbers p N Z).val j} ≤
      μ {Z | (p : ℝ) ^ M < ‖finiteMatrixCorner p 1 Z 0 0‖} := by
  let B : Set (DeltaN N) := {k | ∃ j : Fin N, (M : Exponent) < k.val j}
  let A : Set (FinMat p N) := {Z | (p : ℝ) ^ M < ‖finiteMatrixCorner p 1 Z 0 0‖}
  have hB : MeasurableSet B := (Set.to_countable _).measurableSet
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (((measurable_pi_apply 0).comp (measurable_pi_apply 0)).comp
      (continuous_finiteMatrixCorner p 1 N).measurable).norm
  have hA1 : MeasurableSet {Z : FinMat p 1 | (p : ℝ) ^ M < ‖Z 0 0‖} := by measurability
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
    have h := hscalar k hk
    rw [projectedFiniteOrbitalMeasure,
      Measure.map_apply (continuous_finiteMatrixCorner p 1 N).measurable hA1] at h
    exact h
  · rw [Set.indicator_of_notMem hk]
    exact zero_le

/-- If the source top parameter exceeds a threshold, almost every large corner
eventually has an exponent above that threshold. -/
theorem ergodicLaw_spectrumTail_tendsto_one (k : Delta) (M : ℤ)
    (hk : (M : Exponent) < k.val 0) :
    Tendsto (fun N : ℕ => ergodicLaw p k {Z | ∃ j : Fin (N + 1),
      (M : Exponent) < (singularNumbers p (N + 1) (corner p (N + 1) Z)).val j})
      atTop (𝓝 1) := by
  let E : ℕ → Set (InfMat p) := fun N => {Z | ∃ j : Fin (N + 1),
    (M : Exponent) < (singularNumbers p (N + 1) (corner p (N + 1) Z)).val j}
  have hm (N : ℕ) : MeasurableSet (E N) :=
    ((Set.to_countable {l : DeltaN (N + 1) | ∃ j, (M : Exponent) < l.val j}).measurableSet.preimage
      (measurable_singularNumbers p (N + 1))).preimage (measurable_corner p (N + 1))
  have hstable : ∀ᵐ Z ∂ergodicLaw p k, ∀ᶠ N in atTop, Z ∈ E N ↔ Z ∈ Set.univ := by
    filter_upwards [ergodicLaw_ae_cornerSpectrumConverges_parameter p k] with Z hZ
    have htop := (hZ.shiftedCornerExponent p 0).eventually_const_lt hk
    filter_upwards [htop] with N hN
    rw [shiftedCornerExponent, dite_eq_left (Nat.zero_lt_succ N)] at hN
    exact iff_of_true ⟨0, hN⟩ (Set.mem_univ Z)
  have h := tendsto_measure_of_ae_eventually_mem_iff (ergodicLaw p k) E Set.univ hm
    MeasurableSet.univ hstable
  simpa only [measure_univ] using h

/-- A fixed positive finite scalar tail lower bound works for every actual source
law whose top parameter exceeds the threshold. -/
theorem exists_uniform_ergodicLaw_scalar_tail_lower_bound :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≠ ∞ ∧ ∀ (k : Delta) (M : ℤ),
      (M : Exponent) < k.val 0 → δ ≤ ergodicLaw p k (sourceScalarTail p M) := by
  obtain ⟨N₀, δ, hδ, hscalar⟩ := exists_uniform_scalar_orbital_tail_lower_bound p
  let c : ℝ≥0∞ := min δ 1
  have hc : 0 < c := lt_min hδ zero_lt_one
  have hctop : c ≠ ∞ := ne_top_of_le_ne_top (by simp) (min_le_right δ 1)
  refine ⟨c, hc, hctop, fun k M hk => ?_⟩
  have hbound (N : ℕ) (hN : N₀ ≤ N + 1) : c * ergodicLaw p k {Z | ∃ j : Fin (N + 1),
      (M : Exponent) < (singularNumbers p (N + 1) (corner p (N + 1) Z)).val j} ≤
      ergodicLaw p k (sourceScalarTail p M) := by
    have hb : MeasurableSet {Z : FinMat p (N + 1) | ∃ j,
        (M : Exponent) < (singularNumbers p (N + 1) Z).val j} :=
      (Set.to_countable {l : DeltaN (N + 1) | ∃ j, (M : Exponent) < l.val j}).measurableSet.preimage
        (measurable_singularNumbers p (N + 1))
    have ha : MeasurableSet {Z : FinMat p (N + 1) |
        (p : ℝ) ^ M < ‖finiteMatrixCorner p 1 Z 0 0‖} := measurableSet_lt measurable_const
      (((measurable_pi_apply 0).comp (measurable_pi_apply 0)).comp
        (continuous_finiteMatrixCorner p 1 (N + 1)).measurable).norm
    have h := finiteInvariant_integer_spectrumTail_mul_le_scalar p
      ((ergodicLaw p k).map (corner p (N + 1)))
      (invariant_corner_map_finiteAction p _ (ergodicLaw_isInvariant p k) (N + 1)) M c
      (fun l hl => (min_le_left δ 1).trans (hscalar (N + 1) hN l M hl))
    rw [Measure.map_apply (measurable_corner p (N + 1)) hb,
      Measure.map_apply (measurable_corner p (N + 1)) ha] at h
    have heq : (corner p (N + 1)) ⁻¹' {Y : FinMat p (N + 1) |
        (p : ℝ) ^ M < ‖finiteMatrixCorner p 1 Y 0 0‖} = sourceScalarTail p M := by
      ext Z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        finiteMatrixCorner_corner p (Nat.succ_le_succ (Nat.zero_le N)), corner,
        sourceScalarTail, Fin.val_zero]
    rw [heq] at h
    exact h
  have ht := ENNReal.Tendsto.const_mul (ergodicLaw_spectrumTail_tendsto_one p k M hk)
    (a := c) (Or.inr hctop)
  rw [mul_one] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop N₀] with N hN
  exact hbound N (by omega)

/-- Closed scalar tails of any finite measure vanish at infinity. -/
def closedScalarEntryTail (M : ℕ) : Set (InfMat p) := {Z | (p : ℝ) ^ M ≤ ‖Z 0 0‖}

theorem isClosed_closedScalarEntryTail (M : ℕ) : IsClosed (closedScalarEntryTail p M) :=
  isClosed_le continuous_const (((continuous_apply 0).comp (continuous_apply 0)).norm)

theorem tendsto_measure_closedScalarEntryTail (μ : Measure (InfMat p)) [IsFiniteMeasure μ] :
    Tendsto (fun M : ℕ => μ (closedScalarEntryTail p M)) atTop (𝓝 0) := by
  have hmono : Antitone (closedScalarEntryTail p) := by
    intro M K hMK Z hZ
    exact (pow_le_pow_right₀ (prime_real_one_lt p).le hMK).trans hZ
  have hempty : (⋂ M : ℕ, closedScalarEntryTail p M) = ∅ := by
    ext Z
    simp only [Set.mem_iInter, closedScalarEntryTail, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have ht : Tendsto (fun M : ℕ => (p : ℝ) ^ M) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (prime_real_one_lt p)
    obtain ⟨M, hM⟩ := (ht.eventually (eventually_gt_atTop ‖Z 0 0‖)).exists
    exact not_le_of_gt hM (h M)
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := closedScalarEntryTail p)
    (fun M => (isClosed_closedScalarEntryTail p M).measurableSet.nullMeasurableSet)
    hmono ⟨0, measure_ne_top _ _⟩
  simpa only [hempty, measure_empty, Function.comp_def] using h

/-- Weak convergence of actual source laws to any probability measure forces
an eventual common natural upper bound on their top source parameters. -/
theorem exists_eventually_parameterTop_le_of_tendsto_probabilityMeasure
    (u : ℕ → Delta) (ν : ProbabilityMeasure (InfMat p))
    (hconv : Tendsto (fun n => (ergodicLaw p (u n)).toProbabilityMeasure) atTop (𝓝 ν)) :
    ∃ M : ℕ, ∀ᶠ n in atTop, (u n).val 0 ≤ (M : Exponent) := by
  let : HasOuterApproxClosed (InfMat p) :=
    inferInstanceAs (HasOuterApproxClosed (ℕ → ℕ → ℚ_[p]))
  obtain ⟨δ, hδ, hδtop, hscalar⟩ := exists_uniform_ergodicLaw_scalar_tail_lower_bound p
  obtain ⟨M, hM⟩ := ((tendsto_measure_closedScalarEntryTail p (ν : Measure (InfMat p))).eventually_lt_const hδ).exists
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv
    (isClosed_closedScalarEntryTail p M)
  have hevent : ∀ᶠ n in atTop, ergodicLaw p (u n) (closedScalarEntryTail p M) < δ :=
    eventually_lt_of_limsup_lt (hlimsup.trans_lt hM)
  refine ⟨M, hevent.mono (fun n hn => ?_)⟩
  by_contra htop
  have hk : ((M : ℤ) : Exponent) < (u n).val 0 := lt_of_not_ge htop
  have hlow := hscalar (u n) (M : ℤ) hk
  have hsub : sourceScalarTail p (M : ℤ) ⊆ closedScalarEntryTail p M := by
    intro Z hZ
    change (p : ℝ) ^ M ≤ ‖Z 0 0‖
    simpa only [sourceScalarTail, Set.mem_ofPred_eq, zpow_natCast] using hZ.le
  exact not_le_of_gt hn (hlow.trans (measure_mono hsub))

/-- Source-limit specialization in the integer form used for radial compactness. -/
theorem exists_eventually_parameterTop_le_of_tendsto_ergodicLaw
    (u : ℕ → Delta) (k : Delta)
    (hconv : Tendsto (fun n => (ergodicLaw p (u n)).toProbabilityMeasure) atTop
      (𝓝 (ergodicLaw p k).toProbabilityMeasure)) :
    ∃ M : ℤ, ∀ᶠ n in atTop, (u n).val 0 ≤ (M : Exponent) := by
  obtain ⟨M, hM⟩ := exists_eventually_parameterTop_le_of_tendsto_probabilityMeasure p u
    (ergodicLaw p k).toProbabilityMeasure hconv
  exact ⟨(M : ℤ), hM⟩

end PadicHua
