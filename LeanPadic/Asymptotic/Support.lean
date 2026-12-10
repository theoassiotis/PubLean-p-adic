module

public import LeanPadic.FiniteHua.NegativeLimit
public import LeanPadic.Infinite.Action
public import LeanPadic.Markov.ExplicitMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Proposition 3.8's support argument conditional on the explicitly visible
almost-everywhere corner-spectrum limit input. This module does not assert
regularity or identify an ergodic decomposition. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators Classical ENNReal
namespace PadicHua

/-- The actual coordinate of an `(N+1)`-corner, padded by bottom. -/
def shiftedCornerExponent (p : ℕ) [Fact p.Prime] (Z : InfMat p) (j N : ℕ) : Exponent :=
  if h : j < N + 1 then
    (singularNumbers p (N + 1) (corner p (N + 1) Z)).val ⟨j, h⟩ else ⊥

variable (p : ℕ) [Fact p.Prime]

/-- Relational corner convergence is convergence of the actual unique singular numbers. -/
theorem CornerSpectrumConverges.shiftedCornerExponent {Z : InfMat p} {k : Delta}
    (h : CornerSpectrumConverges p Z k) (j : ℕ) :
    Tendsto (fun N => shiftedCornerExponent p Z j N) atTop (𝓝 (k.val j)) := by
  obtain ⟨κ, hκ, hlim⟩ := h
  have heq (N : ℕ) : κ N = singularNumbers p N (corner p N Z) :=
    (singularNumbers_eq_of_witness p _ _ (hκ N)).symm
  have ht := (hlim j).comp (tendsto_add_atTop_nat 1)
  apply ht.congr'
  exact Eventually.of_forall (fun N => by
    dsimp only [Function.comp_apply]
    rw [heq]
    rfl)

/-- In an antitone finite spectrum the nonnegative entries form an initial segment. -/
theorem index_lt_spectrumNonnegativeCount_iff {N : ℕ} (k : DeltaN N) (j : Fin N) :
    j.val < spectrumNonnegativeCount k ↔ (0 : Exponent) ≤ k.val j := by
  apply Fin.lt_card_filter_univ_iff_apply_of_imp
  intro a b hba ha
  exact ha.trans (k.property hba)

/-- Transport the summable lower-count events to every infinite Hua measure. -/
theorem infiniteHua_tsum_nonnegativeCount_lt_ne_top {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (j : ℕ) :
    (∑' N : ℕ, μ {Z | spectrumNonnegativeCount
      (singularNumbers p (N + 1) (corner p (N + 1) Z)) < j}) ≠ ∞ := by
  have heq (N : ℕ) : μ {Z | spectrumNonnegativeCount
      (singularNumbers p (N + 1) (corner p (N + 1) Z)) < j} =
      finiteHua p s (N + 1) {Z | spectrumNonnegativeCount
        (singularNumbers p (N + 1) Z) < j} := by
    have hm : Measurable (fun Z : FinMat p (N + 1) =>
        spectrumNonnegativeCount (singularNumbers p (N + 1) Z)) :=
      (measurable_of_countable (fun k : DeltaN (N + 1) => spectrumNonnegativeCount k)).comp
        (measurable_singularNumbers p (N + 1))
    change μ ((corner p (N + 1)) ⁻¹' {Z | spectrumNonnegativeCount
      (singularNumbers p (N + 1) Z) < j}) = _
    rw [← Measure.map_apply (measurable_corner p _) (measurableSet_lt hm measurable_const),
      hμ.2 (N + 1) (by omega)]
  simp_rw [heq, finiteHua_nonnegativeCount_lt p hs]
  exact ((summable_nat_add_iff 1).mpr (finiteTildeWeight_lower_summable p hs j)).tsum_ofReal_ne_top

/-- Borel–Cantelli: every fixed number of leading corner exponents is eventually nonnegative. -/
theorem infiniteHua_ae_eventually_nonnegative {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    ∀ᵐ Z ∂μ, ∀ j : ℕ, ∀ᶠ N in atTop, (0 : Exponent) ≤ shiftedCornerExponent p Z j N := by
  have hBC (j : ℕ) := ae_eventually_notMem
    (infiniteHua_tsum_nonnegativeCount_lt_ne_top p hs μ hμ (j + 1))
  have hall : ∀ᵐ Z ∂μ, ∀ j : ℕ, ∀ᶠ N in atTop,
      ¬spectrumNonnegativeCount
        (singularNumbers p (N + 1) (corner p (N + 1) Z)) < j + 1 :=
    ae_all_iff.mpr hBC
  filter_upwards [hall] with Z hZ
  intro j
  filter_upwards [hZ j, eventually_ge_atTop j] with N hN hjN
  have hj : j < N + 1 := by omega
  rw [shiftedCornerExponent, dite_eq_left hj]
  apply (index_lt_spectrumNonnegativeCount_iff _ ⟨j, hj⟩).mp
  change j < spectrumNonnegativeCount _
  omega

/-- Nonnegativity of every coordinate of any almost-sure regular spectrum map. -/
theorem infiniteHua_regularMap_ae_nonnegative {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (S : InfMat p → Delta)
    (hreg : ∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) :
    ∀ᵐ Z ∂μ, ∀ j : ℕ, (0 : Exponent) ≤ (S Z).val j := by
  filter_upwards [hreg, infiniteHua_ae_eventually_nonnegative p hs μ hμ] with Z hZ hpos
  intro j
  exact ge_of_tendsto (hZ.shiftedCornerExponent p j) (hpos j)

/-- A uniformly bounded sequence of events has an equally bounded eventual-event set. -/
theorem measure_setOf_eventually_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : ℕ → Set α) (c : ℝ≥0∞) (hbound : ∀ N, μ (A N) ≤ c) :
    μ {z | ∀ᶠ N in atTop, z ∈ A N} ≤ c := by
  let T : ℕ → Set α := fun M => {z | ∀ N, M ≤ N → z ∈ A N}
  have hmono : Monotone T := by
    intro M L hML z hz N hLN
    exact hz N (hML.trans hLN)
  have heq : {z | ∀ᶠ N in atTop, z ∈ A N} = ⋃ M, T M := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact eventually_atTop
  rw [heq, hmono.measure_iUnion]
  apply iSup_le
  intro M
  exact (measure_mono (show T M ⊆ A M from fun z hz => hz M le_rfl)).trans (hbound M)

/-- The finite positive-count tightness bound transported to an infinite Hua measure. -/
theorem infiniteHua_positiveCount_tight {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N : ℕ, μ {Z | K ≤ spectrumTailCount
      (singularNumbers p (N + 1) (corner p (N + 1) Z)) 0} ≤ ENNReal.ofReal ε := by
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨K, hK⟩ := finiteHua_firstPositiveColumn_tight p hs hε
  refine ⟨K, fun N => ?_⟩
  have hm : Measurable (fun Z : FinMat p (N + 1) =>
      spectrumTailCount (singularNumbers p (N + 1) Z) 0) :=
    (measurable_of_countable (fun k : DeltaN (N + 1) => spectrumTailCount k 0)).comp
      (measurable_singularNumbers p (N + 1))
  have hsmall : ENNReal.ofReal (1 - ε) ≤ μ {Z | spectrumTailCount
      (singularNumbers p (N + 1) (corner p (N + 1) Z)) 0 < K} := by
    change ENNReal.ofReal (1 - ε) ≤ μ ((corner p (N + 1)) ⁻¹'
      {Z | spectrumTailCount (singularNumbers p (N + 1) Z) 0 < K})
    rw [← Measure.map_apply (measurable_corner p _) (measurableSet_lt hm measurable_const),
      hμ.2 (N + 1) (by omega)]
    exact hK (N + 1)
  have hmeas : MeasurableSet {Z : InfMat p | spectrumTailCount
      (singularNumbers p (N + 1) (corner p (N + 1) Z)) 0 < K} :=
    (measurableSet_lt hm measurable_const).preimage (measurable_corner p _)
  have hcompl : {Z : InfMat p | K ≤ spectrumTailCount
      (singularNumbers p (N + 1) (corner p (N + 1) Z)) 0} =
      {Z | spectrumTailCount (singularNumbers p (N + 1) (corner p (N + 1) Z)) 0 < K}ᶜ := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [hcompl, prob_compl_eq_one_sub hmeas]
  calc
    _ ≤ 1 - ENNReal.ofReal (1 - ε) := tsub_le_tsub_left hsmall 1
    _ ≤ ENNReal.ofReal ε := by
      apply tsub_le_iff_right.mpr
      have h := (ENNReal.ofReal_add_le (p := ε) (q := 1 - ε))
      simpa only [show ε + (1 - ε) = 1 by ring, ENNReal.ofReal_one] using h

/-- A regular limit cannot have every coordinate strictly positive. -/
theorem infiniteHua_regularMap_all_positive_null {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (S : InfMat p → Delta)
    (hreg : ∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) :
    μ {Z | ∀ j : ℕ, (0 : Exponent) < (S Z).val j} = 0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨K, hK⟩ := infiniteHua_positiveCount_tight p hs μ hμ
    (show 0 < (ε : ℝ) by exact_mod_cast hε)
  let A : ℕ → Set (InfMat p) := fun N => {Z | K ≤ spectrumTailCount
    (singularNumbers p (N + 1) (corner p (N + 1) Z)) 0}
  have hincl : {Z | ∀ j : ℕ, (0 : Exponent) < (S Z).val j} ≤ᵐ[μ]
      {Z | ∀ᶠ N in atTop, Z ∈ A N} := by
    filter_upwards [hreg] with Z hZ
    intro hpos
    have ht := (hZ.shiftedCornerExponent p K).eventually_const_lt (hpos K)
    filter_upwards [ht, eventually_ge_atTop K] with N hN hKN
    have hj : K < N + 1 := by omega
    rw [shiftedCornerExponent, dite_eq_left hj] at hN
    have hcount := (index_lt_spectrumTailCount_iff
      (singularNumbers p (N + 1) (corner p (N + 1) Z)) 0 ⟨K, hj⟩).mpr hN
    change K ≤ spectrumTailCount _ 0
    change K < spectrumTailCount _ 0 at hcount
    omega
  calc
    _ ≤ μ {Z | ∀ᶠ N in atTop, Z ∈ A N} := measure_mono_ae hincl
    _ ≤ ENNReal.ofReal (ε : ℝ) := measure_setOf_eventually_le μ A _ hK
    _ = 0 + (ε : ℝ≥0∞) := by simp

/-- Proposition 3.8 support, conditional exactly on the visible regular-limit input. -/
theorem infiniteHua_regularMap_ae_deltaZero {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (S : InfMat p → Delta)
    (hreg : ∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) :
    ∀ᵐ Z ∂μ, S Z ∈ deltaZero := by
  have hnot : ∀ᵐ Z ∂μ, ¬∀ j : ℕ, (0 : Exponent) < (S Z).val j := by
    rw [ae_iff]
    simpa only [not_not] using infiniteHua_regularMap_all_positive_null p hs μ hμ S hreg
  filter_upwards [infiniteHua_regularMap_ae_nonnegative p hs μ hμ S hreg, hnot] with Z hnon hnot
  refine ⟨hnon, ?_⟩
  push Not at hnot
  obtain ⟨M, hM⟩ := hnot
  have hz : (S Z).val M = 0 := le_antisymm hM (hnon M)
  refine ⟨M, fun j hj => ?_⟩
  exact le_antisymm (((S Z).property hj).trans_eq hz) (hnon j)

/-- The pushforward by any measurable regular spectrum map is supported on `Delta₀`.
The almost-everywhere corner-limit premise is retained explicitly. -/
theorem infiniteHua_regularMap_support {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (S : InfMat p → Delta)
    (hS : Measurable S) (hreg : ∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) :
    μ.map S deltaZeroᶜ = 0 := by
  rw [Measure.map_apply hS deltaZero_measurableSet.compl]
  exact ae_iff.mp (infiniteHua_regularMap_ae_deltaZero p hs μ hμ S hreg)

end PadicHua
