module

public import LeanPadic.Asymptotic.Support
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Computational identification of the regular spectrum law, conditional on
an explicitly supplied almost-everywhere corner-spectrum limit map. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators Classical ENNReal
namespace PadicHua

/-- A column history ending at the first zero column determines a partition. -/
theorem partition_eq_of_column_prefix (lam mu : Partition)
    (h : ∀ i : Fin (partitionHeight lam + 1), columnLength mu i.val = columnLength lam i.val) :
    mu = lam := by
  apply columnLength_injective
  funext i
  by_cases hi : i ≤ partitionHeight lam
  · exact h ⟨i, by omega⟩
  · have hzero : columnLength mu (partitionHeight lam) = 0 := by
      rw [h ⟨partitionHeight lam, by omega⟩, columnLength_eq_zero_of_height_le lam _ le_rfl]
    have hle := columnLength_antitone mu (show partitionHeight lam ≤ i by omega)
    rw [hzero, columnLength_eq_zero_of_height_le lam i (by omega)] at *
    exact Nat.eq_zero_of_le_zero hle

/-- Strict integer tail counts agree with the finite positive columns. -/
theorem spectrumTailCount_eq_finiteColumnLength {N : ℕ} (k : DeltaN N) (i : ℕ) :
    spectrumTailCount k (i : ℤ) = finiteColumnLength k i := by
  unfold spectrumTailCount finiteColumnLength
  congr 1
  apply Finset.filter_congr
  intro j hj
  cases k.val j using WithBot.recBotCoe with
  | bot => simp only [not_lt_bot, WithBot.not_coe_le_bot]
  | coe z =>
    simp only [WithBot.coe_lt_coe, WithBot.coe_le_coe]
    omega

variable (p : ℕ) [Fact p.Prime]

/-- Lemma 3.10 for the actual unique corner singular numbers. -/
theorem CornerSpectrumConverges.positiveColumns_stable {Z : InfMat p} (lam : Partition)
    (h : CornerSpectrumConverges p Z (partitionParameter lam)) :
    ∀ᶠ N in atTop, ∀ i : ℕ,
      spectrumTailCount (singularNumbers p N (corner p N Z)) (i : ℤ) = columnLength lam i := by
  obtain ⟨κ, hκ, hlim⟩ := h
  have hstable := finiteColumnLength_eventually_eq κ lam hlim
  filter_upwards [hstable] with N hN
  intro i
  rw [spectrumTailCount_eq_finiteColumnLength,
    singularNumbers_eq_of_witness p _ _ (hκ N)]
  exact hN i

/-- Bounded convergence for indicators of eventually stable events. -/
theorem tendsto_measure_of_ae_eventually_mem_iff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A : ℕ → Set α) (B : Set α)
    (hA : ∀ N, MeasurableSet (A N)) (hB : MeasurableSet B)
    (hstable : ∀ᵐ z ∂μ, ∀ᶠ N in atTop, z ∈ A N ↔ z ∈ B) :
    Tendsto (fun N => μ (A N)) atTop (𝓝 (μ B)) := by
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun N => (A N).indicator (fun _ => (1 : ℝ≥0∞)) z)
      atTop (𝓝 (B.indicator (fun _ => (1 : ℝ≥0∞)) z)) := by
    filter_upwards [hstable] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with N hN
    simp only [Set.indicator_apply, hN]
  have hconv := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (fun _ : α => (1 : ℝ≥0∞))
    (fun N => measurable_const.indicator (hA N))
    (fun N => Eventually.of_forall (fun z => by
      simp only [Set.indicator_apply]
      split_ifs <;> simp))
    (by simpa only [lintegral_const, one_mul] using (measure_ne_top μ Set.univ)) hlim
  simpa only [lintegral_indicator_const (hA _) 1, lintegral_indicator_const hB 1, one_mul] using hconv

/-- The finite cylinder selecting one partition, with its zero endpoint included. -/
def partitionCornerEvent (N : ℕ) (lam : Partition) : Set (InfMat p) :=
  {Z | ∀ i : Fin (partitionHeight lam + 1),
    spectrumTailCount (singularNumbers p N (corner p N Z)) (i.val : ℤ) = columnLength lam i.val}

@[measurability] theorem measurableSet_partitionCornerEvent (N : ℕ) (lam : Partition) :
    MeasurableSet (partitionCornerEvent p N lam) := by
  have hD : MeasurableSet {k : DeltaN N | ∀ i : Fin (partitionHeight lam + 1),
      spectrumTailCount k (i.val : ℤ) = columnLength lam i.val} := (Set.to_countable _).measurableSet
  exact hD.preimage ((measurable_singularNumbers p N).comp (measurable_corner p N))

/-- On almost every regular path, a finite selecting cylinder eventually agrees
with the atom of its limiting partition. -/
theorem regularMap_partitionCornerEvent_stable {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (S : InfMat p → Delta)
    (hreg : ∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) (lam : Partition) :
    ∀ᵐ Z ∂μ, ∀ᶠ N in atTop,
      Z ∈ partitionCornerEvent p N lam ↔ S Z = partitionParameter lam := by
  filter_upwards [hreg, infiniteHua_regularMap_ae_deltaZero p hs μ hμ S hreg] with Z hZ hzero
  rw [← range_partitionParameter] at hzero
  obtain ⟨mu, hmu⟩ := hzero
  rw [← hmu] at hZ
  filter_upwards [hZ.positiveColumns_stable p mu] with N hN
  change (∀ i : Fin (partitionHeight lam + 1),
    spectrumTailCount (singularNumbers p N (corner p N Z)) (i.val : ℤ) = columnLength lam i.val) ↔ _
  simp only [hN, ← hmu, partitionParameter_injective.eq_iff]
  exact ⟨partition_eq_of_column_prefix lam mu, fun h => by subst mu; intro i; rfl⟩

/-- Finite Hua probabilities of the selecting cylinders converge to equation (8). -/
theorem infiniteHua_partitionCornerEvent_tendsto {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (lam : Partition) :
    Tendsto (fun N => μ (partitionCornerEvent p (N + 1) lam)) atTop
      (𝓝 (ENNReal.ofReal (partitionWeight p s lam))) := by
  have heq (N : ℕ) : μ (partitionCornerEvent p (N + 1) lam) =
      finiteHua p s (N + 1) {Z | ∀ i : Fin (partitionHeight lam + 1),
        spectrumTailCount (singularNumbers p (N + 1) Z) (i.val : ℤ) = columnLength lam i.val} := by
    let A : Set (FinMat p (N + 1)) := {Z | ∀ i : Fin (partitionHeight lam + 1),
      spectrumTailCount (singularNumbers p (N + 1) Z) (i.val : ℤ) = columnLength lam i.val}
    have hD : MeasurableSet {k : DeltaN (N + 1) | ∀ i : Fin (partitionHeight lam + 1),
        spectrumTailCount k (i.val : ℤ) = columnLength lam i.val} :=
      (Set.to_countable _).measurableSet
    have hm : MeasurableSet A := hD.preimage (measurable_singularNumbers p (N + 1))
    change μ ((corner p (N + 1)) ⁻¹' A) = finiteHua p s (N + 1) A
    rw [← Measure.map_apply (measurable_corner p _) hm, hμ.2 (N + 1) (by omega)]
  have ht := (tendsto_finiteHua_positiveColumn_cylinder p hs (partitionHeight lam)
    (fun i => columnLength lam i.val)).comp (tendsto_add_atTop_nat 1)
  have hweight : initialWeight p s (columnLength lam 0) *
      (∏ i : Fin (partitionHeight lam), transitionWeight p s
        (columnLength lam i.val) (columnLength lam (i.val + 1))) = partitionWeight p s lam := by
    rw [Fin.prod_univ_eq_prod_range (fun i => transitionWeight p s
      (columnLength lam i) (columnLength lam (i + 1))) (partitionHeight lam)]
    exact markov_path_weight_eq_partitionWeight p hs lam
  simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ] at ht
  rw [hweight] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun N => (heq N).symm)

/-- Every limiting partition atom has exactly its unrescaled equation (8) mass. -/
theorem infiniteHua_regularMap_partition_atom {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (S : InfMat p → Delta)
    (hS : Measurable S) (hreg : ∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) (lam : Partition) :
    μ.map S {partitionParameter lam} = ENNReal.ofReal (partitionWeight p s lam) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hlimit := tendsto_measure_of_ae_eventually_mem_iff μ
    (fun N => partitionCornerEvent p N lam) {Z | S Z = partitionParameter lam}
    (fun N => measurableSet_partitionCornerEvent p N lam)
    (hS (measurableSet_singleton _))
    (regularMap_partitionCornerEvent_stable p hs μ hμ S hreg lam)
  have heq : μ {Z | S Z = partitionParameter lam} = ENNReal.ofReal (partitionWeight p s lam) :=
    tendsto_nhds_unique (hlimit.comp (tendsto_add_atTop_nat 1))
      (infiniteHua_partitionCornerEvent_tendsto p hs μ hμ lam)
  rw [Measure.map_apply hS (measurableSet_singleton _)]
  exact heq

/-- A measure supported on the actual partition image is determined by its atoms. -/
theorem deltaZero_measure_apply_eq_tsum (ν : Measure Delta) (hsupp : ν deltaZeroᶜ = 0)
    (A : Set Delta) (hA : MeasurableSet A) :
    ν A = ∑' lam : Partition, if partitionParameter lam ∈ A then
      ν {partitionParameter lam} else 0 := by
  let : Countable Partition := partition_countable
  have hmem : ∀ᵐ k ∂ν, k ∈ deltaZero := by
    rw [ae_iff]
    exact hsupp
  have hcover : (⋃ lam : Partition, ({partitionParameter lam} : Set Delta) ∩ A) =
      A ∩ deltaZero := by
    rw [← range_partitionParameter]
    ext k
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨lam, heq, hk⟩
      exact ⟨hk, lam, heq.symm⟩
    · rintro ⟨hk, lam, heq⟩
      exact ⟨lam, heq.symm, hk⟩
  have hdisj : Pairwise (fun lam mu : Partition =>
      Disjoint (({partitionParameter lam} : Set Delta) ∩ A) ({partitionParameter mu} ∩ A)) := by
    intro lam mu hne
    apply Set.disjoint_left.mpr
    rintro k ⟨hklam, hkA⟩ ⟨hkmu, hkA'⟩
    have heq : partitionParameter lam = partitionParameter mu :=
      (Set.mem_singleton_iff.mp hklam).symm.trans (Set.mem_singleton_iff.mp hkmu)
    exact hne (partitionParameter_injective heq)
  calc
    _ = ν (A ∩ deltaZero) := by
      simpa only [Set.inter_comm] using (Measure.measure_inter_eq_of_ae (s := A) hmem).symm
    _ = ν (⋃ lam : Partition, ({partitionParameter lam} : Set Delta) ∩ A) := by rw [hcover]
    _ = ∑' lam : Partition, ν ({partitionParameter lam} ∩ A) :=
      measure_iUnion hdisj (fun lam => (measurableSet_singleton _).inter hA)
    _ = _ := by
      apply tsum_congr
      intro lam
      by_cases h : partitionParameter lam ∈ A
      · simp only [Set.singleton_inter_of_mem h, ite_eq_left h]
      · simp only [Set.singleton_inter_of_notMem h, ite_eq_right h, measure_empty]

/-- Computational identification of the limiting spectrum law. The almost-everywhere
regular corner-spectrum input is explicit and no ergodic-decomposition claim is made. -/
theorem infiniteHua_regularMap_eq_explicitDecomposition {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (S : InfMat p → Delta)
    (hS : Measurable S) (hreg : ∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) :
    μ.map S = explicitDecomposition p s := by
  apply Measure.ext
  intro A hA
  rw [deltaZero_measure_apply_eq_tsum (μ.map S)
      (infiniteHua_regularMap_support p hs μ hμ S hS hreg) A hA,
    deltaZero_measure_apply_eq_tsum (explicitDecomposition p s)
      (explicitDecomposition_support p s) A hA]
  apply tsum_congr
  intro lam
  rw [infiniteHua_regularMap_partition_atom p hs μ hμ S hS hreg lam,
    explicitDecomposition_singleton p s lam]

end PadicHua
