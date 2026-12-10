module

public import LeanPadic.FiniteHua.ColumnLaw
public import LeanPadic.Markov.ExplicitMeasure
public import LeanPadic.Infinite.HuaMeasure
public import LeanPadic.Singular.Interlacing

/-! Uniform domination of the actual finite positive-partition laws. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- A finite bound independent of both matrix size and positive partition. -/
def finitePositiveBound (s : ℝ) : ℝ :=
  (qPochhammerInf (q p) (q p) ^ 2 * qPochhammerInf (a p s) (q p) ^ 2)⁻¹

theorem finitePositiveBound_pos {s : ℝ} (hs : -1 < s) :
    0 < finitePositiveBound p s := by
  exact inv_pos.mpr (mul_pos (pow_pos (qPochhammerInf_pos (q_pos p).le
    (q_lt_one p) (q_pos p).le (q_lt_one p)) 2)
    (pow_pos (hua_pochhammer_converges_positive p hs).2 2))

theorem finitePositiveReweight_le_bound {s : ℝ} (hs : -1 < s) (N y : ℕ) :
    finitePositiveReweight p s N y ≤ finitePositiveBound p s := by
  let Q := qPochhammer (q p) (q p)
  let A := qPochhammer (a p s) (q p)
  let Qi := qPochhammerInf (q p) (q p)
  let Ai := qPochhammerInf (a p s) (q p)
  have hQi : 0 < Qi := qPochhammerInf_pos (q_pos p).le (q_lt_one p)
    (q_pos p).le (q_lt_one p)
  have hAi : 0 < Ai := (hua_pochhammer_converges_positive p hs).2
  have hQ (j : ℕ) : Qi ≤ Q j ∧ Q j ≤ 1 :=
    qPochhammerInf_le_partial_le_one (q_pos p).le (q_lt_one p)
      (q_pos p).le (q_lt_one p) j
  have hA (j : ℕ) : Ai ≤ A j ∧ A j ≤ 1 :=
    qPochhammerInf_le_partial_le_one (a_pos p s).le (a_lt_one p hs)
      (q_pos p).le (q_lt_one p) j
  have hAp (j : ℕ) : 0 < A j := a_pochhammer_pos p hs j
  have hQp (j : ℕ) : 0 < Q j := q_pochhammer_pos p j
  have hnum : A N ^ 2 * Q N ^ 2 ≤ 1 := by
    have hAsq : A N ^ 2 ≤ 1 := by nlinarith [(hAp N).le, (hA N).2]
    have hQsq : Q N ^ 2 ≤ 1 := by nlinarith [(hQp N).le, (hQ N).2]
    calc
      _ ≤ A N ^ 2 * 1 := mul_le_mul_of_nonneg_left hQsq (sq_nonneg _)
      _ ≤ 1 := by simpa only [mul_one] using hAsq
  have hC : huaConstant p s N * Q N ^ 2 ≤ 1 / Ai := by
    calc
      _ = (A N ^ 2 * Q N ^ 2) / A (2 * N) := by unfold huaConstant; ring
      _ ≤ 1 / A (2 * N) := div_le_div_of_nonneg_right hnum (hAp _).le
      _ ≤ 1 / Ai := one_div_le_one_div_of_le hAi (hA _).1
  by_cases hy : y ≤ N
  · simp only [finitePositiveReweight, hy, reduceIte]
    change (huaConstant p s N * Q N ^ 2) / (Q (N-y)^2 * Ai) ≤ (Qi^2*Ai^2)⁻¹
    calc
      _ ≤ (1 / Ai) / (Qi ^ 2 * Ai) :=
        div_le_div₀ (div_nonneg zero_le_one hAi.le) hC
          (mul_pos (pow_pos hQi 2) hAi)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQi.le (hQ _).1 2) hAi.le)
      _ = _ := by ring
  · simp only [finitePositiveReweight, hy, reduceIte]
    exact (finitePositiveBound_pos p hs).le

theorem finitePositivePartitionWeight_le_bound {s : ℝ} (hs : -1 < s)
    (N : ℕ) (lam : Partition) :
    finitePositivePartitionWeight p s N lam ≤
      finitePositiveBound p s * partitionWeight p s lam := by
  rw [finitePositivePartitionWeight_reweight p hs]
  exact mul_le_mul_of_nonneg_right (finitePositiveReweight_le_bound p hs N _)
    (partitionWeight_pos p hs lam).le

/-- Domination holds for every positive-partition event, not just atoms. -/
theorem finitePositivePartitionWeight_event_le {s : ℝ} (hs : -1 < s)
    (N : ℕ) (B : Set Partition) :
    (∑' lam : Partition, if lam ∈ B then
      ENNReal.ofReal (finitePositivePartitionWeight p s N lam) else 0) ≤
      ENNReal.ofReal (finitePositiveBound p s) * partitionLaw p s B := by
  let : Countable Partition := partition_countable
  rw [partitionLaw, Measure.sum_apply _ (Set.to_countable B).measurableSet,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro lam
  simp only [Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (Set.to_countable B).measurableSet]
  by_cases h : lam ∈ B
  · simp only [h, reduceIte, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_mul (finitePositiveBound_pos p hs).le]
    exact ENNReal.ofReal_le_ofReal (finitePositivePartitionWeight_le_bound p hs N lam)
  · simp [h, Set.indicator_of_notMem]

/-- The fixed infinite partition law has a vanishing height tail. -/
theorem tendsto_partitionLaw_height_tail {s : ℝ} (hs : -1 < s) :
    Tendsto (fun M : ℕ => partitionLaw p s {lam | M < partitionHeight lam})
      atTop (𝓝 0) := by
  let : Countable Partition := partition_countable
  let : IsProbabilityMeasure (partitionLaw p s) := partitionLaw_isProbabilityMeasure p hs
  have hset : (⋂ M : ℕ, {lam : Partition | M < partitionHeight lam}) = ∅ := by
    ext lam
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact (lt_irrefl _ (h (partitionHeight lam)))
  have h := tendsto_measure_iInter_atTop
    (μ := partitionLaw p s) (s := fun M : ℕ => {lam | M < partitionHeight lam})
    (fun M => (Set.to_countable _).measurableSet.nullMeasurableSet)
    (fun i j hij lam hlam => lt_of_le_of_lt hij hlam)
    ⟨0, measure_ne_top _ _⟩
  simpa only [hset, measure_empty, Function.comp_def] using h

theorem integerSpectrum_exists_gt_iff_height {N : ℕ} (k : IntegerSpectrum N) (M : ℕ) :
    (∃ j : Fin N, (M : Exponent) < (integerSpectrumParameter k).val j) ↔
      M < partitionHeight (positiveSpectrumPartition k) := by
  by_cases hN : 0 < N
  · rw [positiveSpectrumPartition_height, dite_eq_left hN]
    constructor
    · rintro ⟨j, hj⟩
      have hj' : (M : ℤ) < k.val j := WithBot.coe_lt_coe.mp hj
      have hle : k.val j ≤ k.val ⟨0, hN⟩ := k.property (show (⟨0, hN⟩ : Fin N) ≤ j from Nat.zero_le _)
      omega
    · intro h
      refine ⟨⟨0, hN⟩, WithBot.coe_lt_coe.mpr ?_⟩
      change (M : ℤ) < k.val ⟨0, hN⟩
      omega
  · have hN0 : N = 0 := by omega
    subst N
    simp [positiveSpectrumPartition_height]

/-- Exact positive-height tail of the actual finite Hua singular spectrum. -/
theorem finiteHua_spectrumTail_eq {s : ℝ} (hs : -1 < s) (N M : ℕ) :
    finiteHua p s N {Z | ∃ j : Fin N,
      (M : Exponent) < (singularNumbers p N Z).val j} =
    ∑' lam : Partition, if M < partitionHeight lam then
      ENNReal.ofReal (finitePositivePartitionWeight p s N lam) else 0 := by
  rw [show {Z : FinMat p N | ∃ j : Fin N,
      (M : Exponent) < (singularNumbers p N Z).val j} =
      singularNumbers p N ⁻¹' {k : DeltaN N | ∃ j, (M : Exponent) < k.val j} from rfl,
    finiteHua_singular_event_tsum p hs]
  simp only [Set.mem_ofPred_eq, integerSpectrum_exists_gt_iff_height]
  convert finiteSingularWeight_positivePartition_tsum p hs N
    (fun lam => M < partitionHeight lam) using 1 <;>
    apply tsum_congr <;> intro lam <;> split_ifs <;> rfl

theorem finiteHua_spectrumTail_le {s : ℝ} (hs : -1 < s) (N M : ℕ) :
    finiteHua p s N {Z | ∃ j : Fin N,
      (M : Exponent) < (singularNumbers p N Z).val j} ≤
      ENNReal.ofReal (finitePositiveBound p s) *
        partitionLaw p s {lam | M < partitionHeight lam} := by
  rw [finiteHua_spectrumTail_eq p hs]
  convert finitePositivePartitionWeight_event_le p hs N
    {lam | M < partitionHeight lam} using 1
  apply tsum_congr
  intro lam
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> rfl

/-- Uniform tightness of the largest positive exponent, including empty matrices. -/
theorem finiteHua_spectrumTail_tight {s : ℝ} (hs : -1 < s)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, finiteHua p s N {Z | ∃ j : Fin N,
      (M : Exponent) < (singularNumbers p N Z).val j} < ε := by
  have hlim := ENNReal.Tendsto.const_mul (tendsto_partitionLaw_height_tail p hs)
    (a := ENNReal.ofReal (finitePositiveBound p s)) (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hlim
  obtain ⟨M, hM⟩ := (hlim.eventually_lt_const hε).exists
  exact ⟨M, fun N => (finiteHua_spectrumTail_le p hs N M).trans_lt hM⟩

/-- Probability of exceeding a fixed bound somewhere in the infinite array. -/
theorem infiniteHua_spectrumTail_le {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) (M : ℕ) :
    μ {Z | ∃ N : ℕ, ∃ j : Fin N,
      (M : Exponent) < (singularNumbers p N (corner p N Z)).val j} ≤
      ENNReal.ofReal (finitePositiveBound p s) *
        partitionLaw p s {lam | M < partitionHeight lam} := by
  let E : ℕ → Set (InfMat p) := fun N => {Z | ∃ j : Fin N,
    (M : Exponent) < (singularNumbers p N (corner p N Z)).val j}
  have hmono : Monotone E := by
    intro N K hNK Z hZ
    obtain ⟨j, hj⟩ := hZ
    exact ⟨j.castLE hNK, hj.trans_le (singularNumbers_corner_mono p Z hNK j)⟩
  have hunion : {Z : InfMat p | ∃ N : ℕ, ∃ j : Fin N,
      (M : Exponent) < (singularNumbers p N (corner p N Z)).val j} = ⋃ N, E N := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
  rw [hunion, hmono.measure_iUnion]
  apply iSup_le
  intro N
  by_cases hN : 1 ≤ N
  · have hmeas : MeasurableSet {Z : FinMat p N | ∃ j : Fin N,
        (M : Exponent) < (singularNumbers p N Z).val j} := by
      exact (Set.to_countable {k : DeltaN N | ∃ j, (M : Exponent) < k.val j}).measurableSet.preimage
        (measurable_singularNumbers p N)
    have heq : μ (E N) = finiteHua p s N {Z | ∃ j : Fin N,
        (M : Exponent) < (singularNumbers p N Z).val j} := by
      rw [← hμ.2 N hN, Measure.map_apply (measurable_corner p N) hmeas]
      rfl
    rw [heq]
    exact finiteHua_spectrumTail_le p hs N M
  · have hN0 : N = 0 := by omega
    subst N
    have hE : E 0 = ∅ := by ext Z; simp [E]
    rw [hE, measure_empty]
    exact zero_le

/-- A genuine infinite Hua law almost surely has a single bound for every
singular exponent of every finite square corner. -/
theorem infiniteHua_ae_bounded_spectrum {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    ∀ᵐ Z ∂μ, ∃ M : ℕ, ∀ N : ℕ, ∀ j : Fin N,
      (singularNumbers p N (corner p N Z)).val j ≤ (M : Exponent) := by
  let E : ℕ → Set (InfMat p) := fun M => {Z | ∃ N : ℕ, ∃ j : Fin N,
    (M : Exponent) < (singularNumbers p N (corner p N Z)).val j}
  have hlim := ENNReal.Tendsto.const_mul (tendsto_partitionLaw_height_tail p hs)
    (a := ENNReal.ofReal (finitePositiveBound p s)) (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hlim
  have hz : μ (⋂ M, E M) = 0 := by
    apply le_antisymm _ zero_le
    apply ge_of_tendsto hlim
    exact Eventually.of_forall (fun M =>
      (measure_mono (Set.iInter_subset E M)).trans (infiniteHua_spectrumTail_le p hs μ hμ M))
  rw [ae_iff]
  have hset : {Z : InfMat p | ¬∃ M : ℕ, ∀ N : ℕ, ∀ j : Fin N,
      (singularNumbers p N (corner p N Z)).val j ≤ (M : Exponent)} = ⋂ M, E M := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, E, not_exists, not_forall, not_le]
  rwa [hset]

end PadicHua
