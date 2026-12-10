module

public import LeanPadic.Infinite.Uniqueness
public import LeanPadic.Infinite.BoundedSpectrum
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Weak convergence from square-corner marginals under common compact support. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

local instance (N : ℕ) : TopologicalSpace.PseudoMetrizableSpace (FinMat p N) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin N → Fin N → ℚ_[p]))

theorem continuous_corner (N : ℕ) : Continuous (corner p N) := by
  fun_prop [corner]

/-- A common entry bound is a compact subset of the countable matrix product. -/
theorem isCompact_entryBound (R : ℝ) :
    IsCompact {Z : InfMat p | ∀ i j, ‖Z i j‖ ≤ R} := by
  have hrow : IsCompact {x : ℕ → ℚ_[p] | ∀ j, x j ∈ Metric.closedBall 0 R} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall (0 : ℚ_[p]) R)
  have hmat := isCompact_pi_infinite (fun _ : ℕ => hrow)
  simpa only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using hmat

theorem ergodicLaw_entryBound_compl (k : Delta) (b : ℤ)
    (hb : k.val 0 ≤ (b : Exponent)) :
    ergodicLaw p k {Z : InfMat p | ∀ i j, ‖Z i j‖ ≤ (p : ℝ) ^ b}ᶜ = 0 := by
  have hmeas : MeasurableSet {Z : InfMat p | ∀ i j, ‖Z i j‖ ≤ (p : ℝ) ^ b} := by
    exact (isCompact_entryBound p _).measurableSet
  rw [ergodicLaw, Measure.map_apply (randomEntry_measurable p k) hmeas.compl]
  have hpre : randomEntry p k ⁻¹' {Z : InfMat p | ∀ i j,
      ‖Z i j‖ ≤ (p : ℝ) ^ b}ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    exact hω (fun i j => randomEntry_norm_le_prime_zpow p k ω b
      (fun n => (k.property (Nat.zero_le n)).trans hb) i j)
  rw [hpre, measure_empty]

/-- Convergent source parameters give a common compact support eventually. -/
theorem eventually_ergodicLaw_common_compact_of_parameter_tendsto
    (K : ℕ → Delta) (k : Delta) (hK : Tendsto K atTop (𝓝 k)) :
    ∃ b : ℤ, ∀ᶠ n in atTop,
      ergodicLaw p (K n) {Z : InfMat p | ∀ i j, ‖Z i j‖ ≤ (p : ℝ) ^ b}ᶜ = 0 := by
  have htop : Tendsto (fun n => (K n).val 0) atTop (𝓝 (k.val 0)) :=
    ((continuous_apply 0).comp continuous_subtype_val).continuousAt.tendsto.comp hK
  obtain ⟨b, hb⟩ : ∃ b : ℤ, k.val 0 < (b : Exponent) := by
    cases h : k.val 0 using WithBot.recBotCoe with
    | bot => exact ⟨0, by simp⟩
    | coe z => exact ⟨z + 1, WithBot.coe_lt_coe.mpr (by omega)⟩
  refine ⟨b, ?_⟩
  filter_upwards [htop.eventually_lt_const hb] with n hn
  exact ergodicLaw_entryBound_compl p (K n) b hn.le

/-- Common compact support and convergence of every nonempty square corner
imply weak convergence of the actual probability measures on infinite matrices. -/
theorem tendsto_probabilityMeasure_of_corner_tendsto_of_common_compact
    (μn : ℕ → ProbabilityMeasure (InfMat p)) (μ : ProbabilityMeasure (InfMat p))
    {K : Set (InfMat p)} (hK : IsCompact K)
    (hmem : ∀ᶠ n in atTop, (μn n : Measure (InfMat p)) Kᶜ = 0)
    (hcorner : ∀ N : ℕ, 1 ≤ N →
      Tendsto (fun n => (μn n).map (corner p N)) atTop (𝓝 (μ.map (corner p N)))) :
    Tendsto μn atTop (𝓝 μ) := by
  let C : Set (ProbabilityMeasure (InfMat p)) :=
    {ν | ∀ n : ℕ, ν Kᶜ ≤ (0 : ℝ≥0)}
  have hC : IsCompact C := by
    exact isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ => 0) (K := fun _ => K) tendsto_const_nhds
      (fun _ => hK) (Or.inr monotone_const)
  apply hC.tendsto_nhds_of_unique_mapClusterPt
    (hmem.mono (fun n hn => by
      intro j
      change ((μn n : Measure (InfMat p)) Kᶜ).toNNReal ≤ 0
      rw [hn]
      simp))
  intro ν _hν hcluster
  apply Subtype.ext
  apply measure_eq_of_corner_eq p (ν : Measure (InfMat p)) (μ : Measure (InfMat p))
  intro N hN
  have hc : Continuous (fun ρ : ProbabilityMeasure (InfMat p) => ρ.map (corner p N)) :=
    ProbabilityMeasure.continuous_map (continuous_corner p N)
  have hcl := hcluster.continuousAt_comp hc.continuousAt
  have heq : ν.map (corner p N) = μ.map (corner p N) :=
    eq_of_nhds_neBot (hcl.clusterPt.mono (hcorner N hN))
  exact congrArg (fun ρ : ProbabilityMeasure (FinMat p N) => (ρ : Measure (FinMat p N))) heq

end PadicHua
