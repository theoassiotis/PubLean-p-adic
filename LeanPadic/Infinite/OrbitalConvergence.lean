module

public import LeanPadic.Infinite.FiniteSpectrumLaw
public import LeanPadic.Infinite.CornerWeakConvergence

/-! The forward implication of Proposition 4.1 for actual zero-padded finite orbitals. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The actual finite matrix embedded in infinite matrices by zero padding. -/
def finiteMatrixEmbed (N : ℕ) (Z : FinMat p N) : InfMat p :=
  fun i j => if hi : i < N then if hj : j < N then Z ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

theorem continuous_finiteMatrixEmbed (N : ℕ) : Continuous (finiteMatrixEmbed p N) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold finiteMatrixEmbed
  split_ifs <;> fun_prop

@[simp] theorem corner_finiteMatrixEmbed (L N : ℕ) (Z : FinMat p N) :
    corner p L (finiteMatrixEmbed p N Z) = finiteMatrixCorner p L Z := rfl

/-- Actual finite orbital probability, embedded as a zero-padded infinite matrix. -/
def paddedFiniteOrbitalMeasure {N : ℕ} (k : DeltaN N) : Measure (InfMat p) :=
  (finiteOrbitalMeasure p k).map (finiteMatrixEmbed p N)

instance paddedFiniteOrbitalMeasure_isProbabilityMeasure {N : ℕ} (k : DeltaN N) :
    IsProbabilityMeasure (paddedFiniteOrbitalMeasure p k) := by
  unfold paddedFiniteOrbitalMeasure
  infer_instance

theorem paddedFiniteOrbitalMeasure_corner {N : ℕ} (k : DeltaN N) (L : ℕ) :
    (paddedFiniteOrbitalMeasure p k).map (corner p L) = projectedFiniteOrbitalMeasure p L k := by
  rw [paddedFiniteOrbitalMeasure, Measure.map_map (measurable_corner p L)
    (continuous_finiteMatrixEmbed p N).measurable]
  rfl

theorem action_finiteMatrixEmbed {N : ℕ} (B C : IntegralGL p N) (Z : FinMat p N) :
    action p B C (finiteMatrixEmbed p N Z) = finiteMatrixEmbed p N (finiteAction p B C Z) := by
  have hc : corner p N (finiteMatrixEmbed p N Z) = Z := by
    funext i j
    simp [corner, finiteMatrixEmbed, i.isLt, j.isLt]
  funext i j
  by_cases hi : i < N
  · by_cases hj : j < N
    · have h := congrFun (congrFun (corner_action p B C (finiteMatrixEmbed p N Z)) ⟨i, hi⟩) ⟨j, hj⟩
      simpa only [hc, corner, finiteMatrixEmbed, dite_eq_left hi, dite_eq_left hj] using h
    · simp [action, leftAction, rightAction, finiteMatrixEmbed, hi, hj]
  · by_cases hj : j < N
    · simp [action, leftAction, rightAction, finiteMatrixEmbed, hi, hj]
    · simp [action, leftAction, rightAction, finiteMatrixEmbed, hi, hj]

/-- The zero-padded N-orbital is invariant under changes of bases in its N-block. -/
theorem paddedFiniteOrbitalMeasure_map_action {N : ℕ} (k : DeltaN N) (B C : IntegralGL p N) :
    (paddedFiniteOrbitalMeasure p k).map (action p B C) = paddedFiniteOrbitalMeasure p k := by
  rw [paddedFiniteOrbitalMeasure, Measure.map_map (measurable_action p B C)
    (continuous_finiteMatrixEmbed p N).measurable]
  rw [show (action p B C) ∘ finiteMatrixEmbed p N =
      finiteMatrixEmbed p N ∘ finiteAction p B C by funext Z; exact action_finiteMatrixEmbed p B C Z]
  rw [← Measure.map_map (continuous_finiteMatrixEmbed p N).measurable
    (continuous_finiteAction p B C).measurable, finiteOrbitalMeasure_map_finiteAction]

/-- Integral changes of bases preserve a common bound on diagonal exponents. -/
theorem finiteAction_diagonal_entry_bound {N : ℕ} (k : DeltaN N) (b : ℤ)
    (hk : ∀ t, k.val t ≤ (b : Exponent)) (B C : IntegralGL p N) (i j : Fin N) :
    ‖finiteAction p B C (Matrix.diagonal (fun t => diagEntry p (k.val t))) i j‖ ≤ (p : ℝ) ^ b := by
  let D : FinMat p N := Matrix.diagonal (fun t => diagEntry p (k.val t))
  have hD : ∀ i j, ‖((p : ℚ_[p]) ^ b • D) i j‖ ≤ 1 := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [D, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      apply le_of_not_gt
      intro h
      exact (not_lt_of_ge (hk i)) ((one_lt_norm_scaled_diagEntry_iff p b (k.val i)).mp h)
    · simp [D, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]
  have h := finiteAction_norm_le_one p B C ((p : ℚ_[p]) ^ b • D) hD i j
  have heq : finiteAction p B C ((p : ℚ_[p]) ^ b • D) =
      (p : ℚ_[p]) ^ b • finiteAction p B C D := by
    simp only [finiteAction, Matrix.mul_smul, Matrix.smul_mul]
  rw [heq] at h
  change ‖(p : ℚ_[p]) ^ b * finiteAction p B C D i j‖ ≤ 1 at h
  rw [norm_mul, Padic.norm_p_zpow, zpow_neg] at h
  simpa only [D, mul_one] using
    (inv_mul_le_iff₀ (zpow_pos (zero_lt_one.trans (prime_real_one_lt p)) b)).mp h

theorem finiteMatrixEmbed_entry_bound {N : ℕ} (Z : FinMat p N) (b : ℤ)
    (hZ : ∀ i j, ‖Z i j‖ ≤ (p : ℝ) ^ b) :
    ∀ i j, ‖finiteMatrixEmbed p N Z i j‖ ≤ (p : ℝ) ^ b := by
  intro i j
  unfold finiteMatrixEmbed
  split_ifs
  · exact hZ _ _
  · simpa using (zpow_nonneg (by positivity : (0 : ℝ) ≤ p) b)
  · simpa using (zpow_nonneg (by positivity : (0 : ℝ) ≤ p) b)

/-- A bound on the finite spectrum gives compact support of its actual embedded orbital law. -/
theorem paddedFiniteOrbitalMeasure_entryBound_compl {N : ℕ} (k : DeltaN N) (b : ℤ)
    (hk : ∀ t, k.val t ≤ (b : Exponent)) :
    paddedFiniteOrbitalMeasure p k {Z : InfMat p | ∀ i j, ‖Z i j‖ ≤ (p : ℝ) ^ b}ᶜ = 0 := by
  have hmeas : MeasurableSet {Z : InfMat p | ∀ i j, ‖Z i j‖ ≤ (p : ℝ) ^ b} :=
    (isCompact_entryBound p _).measurableSet
  unfold paddedFiniteOrbitalMeasure finiteOrbitalMeasure finiteOrbitAverage
  rw [Measure.map_map (continuous_finiteMatrixEmbed p N).measurable
    (continuous_finiteAction_bases p (Matrix.diagonal (fun t => diagEntry p (k.val t)))).measurable,
    Measure.map_apply ((continuous_finiteMatrixEmbed p N).measurable.comp
      (continuous_finiteAction_bases p (Matrix.diagonal (fun t => diagEntry p (k.val t)))).measurable)
      hmeas.compl]
  have hpre : (finiteMatrixEmbed p N ∘ (fun BC : IntegralGL p N × IntegralGL p N =>
      finiteAction p BC.1 BC.2 (Matrix.diagonal (fun t => diagEntry p (k.val t))))) ⁻¹'
      {Z : InfMat p | ∀ i j, ‖Z i j‖ ≤ (p : ℝ) ^ b}ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro BC hBC
    exact hBC (finiteMatrixEmbed_entry_bound p _ b (finiteAction_diagonal_entry_bound p k b hk BC.1 BC.2))
  rw [hpre, measure_empty]

/-- Convergent padded finite spectra yield one compact support eventually. -/
theorem eventually_paddedFiniteOrbitalMeasure_common_compact
    (κ : (N : ℕ) → DeltaN N) (k : Delta)
    (hκ : ∀ j, Tendsto (fun N => paddedFiniteSpectrum (κ N) j) atTop (𝓝 (k.val j))) :
    ∃ b : ℤ, ∀ᶠ N in atTop,
      paddedFiniteOrbitalMeasure p (κ N) {Z : InfMat p | ∀ i j, ‖Z i j‖ ≤ (p : ℝ) ^ b}ᶜ = 0 := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, k.val 0 < (b : Exponent) := by
    cases h : k.val 0 using WithBot.recBotCoe with
    | bot => exact ⟨0, by simp⟩
    | coe z => exact ⟨z + 1, WithBot.coe_lt_coe.mpr (by omega)⟩
  refine ⟨b, ?_⟩
  filter_upwards [(hκ 0).eventually_lt_const hb, eventually_ge_atTop 1] with N hN hpos
  apply paddedFiniteOrbitalMeasure_entryBound_compl p (κ N) b
  intro t
  have htop : (κ N).val ⟨0, by omega⟩ ≤ (b : Exponent) := by
    simpa only [paddedFiniteSpectrum, dite_eq_left (show 0 < N by omega)] using hN.le
  exact ((κ N).property (show (⟨0, by omega⟩ : Fin N) ≤ t from Nat.zero_le t.val)).trans htop

/-- The actual infinite-matrix orbital probabilities converge to the actual source law
whenever the padded finite spectra converge coordinatewise (Proposition 4.1, forward). -/
theorem tendsto_paddedFiniteOrbitalMeasure (κ : (N : ℕ) → DeltaN N) (k : Delta)
    (hκ : ∀ j, Tendsto (fun N => paddedFiniteSpectrum (κ N) j) atTop (𝓝 (k.val j))) :
    Tendsto (fun N => (paddedFiniteOrbitalMeasure p (κ N)).toProbabilityMeasure) atTop
      (𝓝 (ergodicLaw p k).toProbabilityMeasure) := by
  obtain ⟨b, hb⟩ := eventually_paddedFiniteOrbitalMeasure_common_compact p κ k hκ
  apply tendsto_probabilityMeasure_of_corner_tendsto_of_common_compact p
    (fun N => (paddedFiniteOrbitalMeasure p (κ N)).toProbabilityMeasure)
    (ergodicLaw p k).toProbabilityMeasure (isCompact_entryBound p ((p : ℝ) ^ b)) hb
  intro L hL
  convert tendsto_projectedFiniteOrbitalMeasure p κ k hκ L using 1
  · funext N
    apply Subtype.ext
    exact paddedFiniteOrbitalMeasure_corner p (κ N) L
  · congr 1

end PadicHua
