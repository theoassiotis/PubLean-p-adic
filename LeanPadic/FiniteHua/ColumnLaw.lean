module

public import LeanPadic.FiniteHua.Probability
public import LeanPadic.FiniteHua.SpectralEvents

/-! The exact finite positive-column initial law in Theorem 3.5 of
arXiv:2009.04762v2, expressed with `y=N-x` as in Lemma 3.7. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The literal finite law of the number of strictly positive exponents,
zero outside its source support `0≤y≤N`. -/
def finitePositiveInitialWeight (s : ℝ) (N y : ℕ) : ℝ :=
  if y ≤ N then
    (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
      ((p : ℝ) ^ (-(y : ℝ) ^ 2 - s * y) /
        (qPochhammer (q p) (q p) y * qPochhammer (q p) (q p) (N - y) ^ 2 *
          qPochhammer (a p s) (q p) y))
  else 0

theorem finitePositiveInitialWeight_nonneg {s : ℝ} (hs : -1 < s) (N y : ℕ) :
    0 ≤ finitePositiveInitialWeight p s N y := by
  unfold finitePositiveInitialWeight
  split_ifs
  · exact mul_nonneg (mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _))
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        (mul_nonneg (mul_nonneg (q_pochhammer_pos p y).le (sq_nonneg _))
          (a_pochhammer_pos p hs y).le))
  · rfl

theorem finitePositiveInitialWeight_tsum {s : ℝ} (hs : -1 < s) (N : ℕ) :
    (∑' y : ℕ, finitePositiveInitialWeight p s N y) = 1 := by
  rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun y hy => by
    have hny : ¬y ≤ N := by
      have hbound : ¬y < N + 1 := by simpa only [Finset.mem_range] using hy
      omega
    simp only [finitePositiveInitialWeight, hny, reduceIte])]
  convert finiteInitialWeight_sum p hs N using 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [finitePositiveInitialWeight, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hy))]

/-- The exact positive-partition marginal, retaining the finite size cutoff. -/
def finitePositivePartitionWeight (s : ℝ) (N : ℕ) (lam : Partition) : ℝ :=
  if partitionLength lam ≤ N then
    ((huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) /
      qPochhammer (q p) (q p) (N - partitionLength lam) ^ 2) * partitionCore p s lam
  else 0

theorem finitePositivePartitionWeight_ofReal {s : ℝ} (hs : -1 < s) (N : ℕ)
    (lam : Partition) :
    ENNReal.ofReal (finitePositivePartitionWeight p s N lam) =
      (if partitionLength lam ≤ N then
        ENNReal.ofReal ((huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) /
          qPochhammer (q p) (q p) (N - partitionLength lam) ^ 2)
      else 0) * ENNReal.ofReal (partitionCore p s lam) := by
  unfold finitePositivePartitionWeight
  split_ifs
  · exact ENNReal.ofReal_mul (div_nonneg
      (mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _)) (sq_nonneg _))
  · simp only [ENNReal.ofReal_zero, zero_mul]

/-- Summing the signed law over its negative partition gives the literal positive marginal. -/
theorem signedPartitionCoreWeight_positive_marginal {s : ℝ} (hs : -1 < s)
    (N : ℕ) (B : Partition → Prop) :
    (∑' lam : SignedPartitionPair N, if B lam.val.1 then
      ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) else 0) =
      ∑' lam : Partition, if B lam then
        ENNReal.ofReal (finitePositivePartitionWeight p s N lam) else 0 := by
  let S : Set (Partition × Partition) :=
    {lam | partitionLength lam.1 + partitionLength lam.2 ≤ N}
  let e : SignedPartitionPair N ≃ S :=
    { toFun := fun lam => ⟨lam.val, by exact lam.property⟩
      invFun := fun lam => ⟨lam.val, by exact lam.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑' lam : S, if B lam.val.1 then
        ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) else 0 :=
      e.tsum_eq _
    _ = ∑' lam : Partition × Partition,
        if partitionLength lam.1 + partitionLength lam.2 ≤ N then
          (if B lam.1 then ENNReal.ofReal
            (signedPartitionCoreWeight p s N lam.1 lam.2) else 0) else 0 := by
      rw [tsum_subtype S (fun lam => if B lam.1 then
        ENNReal.ofReal (signedPartitionCoreWeight p s N lam.1 lam.2) else 0)]
      apply tsum_congr
      intro lam
      simp only [S, Set.indicator_apply, Set.mem_ofPred_eq]
    _ = _ := by
      rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro lam
      by_cases hB : B lam
      · simp only [hB, reduceIte]
        rw [signedPartitionCoreWeight_inner_tsum p hs N,
          finitePositivePartitionWeight_ofReal p hs]
      · simp only [hB, reduceIte, ite_self, tsum_zero]

/-- Proposition 3.1 summed over all spectra with a prescribed positive-partition event. -/
theorem finiteSingularWeight_positivePartition_tsum {s : ℝ} (hs : -1 < s)
    (N : ℕ) (B : Partition → Prop) :
    (∑' k : IntegerSpectrum N, if B (positiveSpectrumPartition k) then
      ENNReal.ofReal (finiteSingularWeight p s N k) else 0) =
      ∑' lam : Partition, if B lam then
        ENNReal.ofReal (finitePositivePartitionWeight p s N lam) else 0 := by
  rw [← (integerSpectrumSignedPairEquiv N).symm.tsum_eq]
  calc
    _ = ∑' lam : SignedPartitionPair N, if B lam.val.1 then
        ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) else 0 := by
      apply tsum_congr
      intro lam
      change (if B (positiveSpectrumPartition (signedPairIntegerSpectrum lam)) then
        ENNReal.ofReal (finiteSingularWeight p s N (signedPairIntegerSpectrum lam)) else 0) = _
      rw [positiveSpectrumPartition_signedPairIntegerSpectrum, finiteSingularWeight_signedPair]
      rfl
    _ = _ := signedPartitionCoreWeight_positive_marginal p hs N B

/-- Finite positive law relative to the established infinite partition law. -/
def finitePositiveReweight (s : ℝ) (N y : ℕ) : ℝ :=
  if y ≤ N then
    (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) /
      (qPochhammer (q p) (q p) (N - y) ^ 2 * qPochhammerInf (a p s) (q p))
  else 0

theorem finitePositiveReweight_nonneg {s : ℝ} (hs : -1 < s) (N y : ℕ) :
    0 ≤ finitePositiveReweight p s N y := by
  unfold finitePositiveReweight
  split_ifs
  · exact div_nonneg (mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (hua_pochhammer_converges_positive p hs).2.le)
  · rfl

theorem finitePositivePartitionWeight_reweight {s : ℝ} (hs : -1 < s) (N : ℕ)
    (lam : Partition) :
    finitePositivePartitionWeight p s N lam =
      finitePositiveReweight p s N (partitionLength lam) * partitionWeight p s lam := by
  rw [partitionWeight_eq_core_mul]
  unfold finitePositivePartitionWeight finitePositiveReweight
  split_ifs
  · field_simp [ne_of_gt (hua_pochhammer_converges_positive p hs).2]
  · simp only [zero_mul]

theorem finitePositiveReweight_initialWeight {s : ℝ} (hs : -1 < s) (N y : ℕ) :
    finitePositiveReweight p s N y * initialWeight p s y =
      finitePositiveInitialWeight p s N y := by
  unfold finitePositiveReweight finitePositiveInitialWeight initialWeight
  split_ifs
  · field_simp [ne_of_gt (hua_pochhammer_converges_positive p hs).2]
  · simp only [zero_mul]

/-- The actual partition cylinder identity written as its atomic sum. -/
theorem partitionWeight_cylinder_tsum {s : ℝ} (hs : -1 < s) (n : ℕ)
    (x : Fin (n + 1) → ℕ) :
    (∑' lam : Partition, if (∀ i : Fin (n + 1), columnLength lam i.val = x i) then
      ENNReal.ofReal (partitionWeight p s lam) else 0) =
      ENNReal.ofReal (initialWeight p s (x 0) *
        ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) := by
  let : Countable Partition := partition_countable
  have h := partitionLaw_cylinder p hs n x
  rw [partitionLaw, Measure.sum_apply _ ((Set.to_countable _).measurableSet)] at h
  rw [← h]
  apply tsum_congr
  intro lam
  by_cases hmem : ∀ i : Fin (n + 1), columnLength lam i.val = x i
  · simp [Measure.smul_apply, hmem]
  · simp [Measure.smul_apply, hmem]

/-- Theorem 3.5: all positive-column histories have the prescribed finite
initial law and the unchanged transition kernel. -/
theorem finitePositivePartitionWeight_cylinder {s : ℝ} (hs : -1 < s) (N n : ℕ)
    (x : Fin (n + 1) → ℕ) :
    (∑' lam : Partition, if (∀ i : Fin (n + 1), columnLength lam i.val = x i) then
      ENNReal.ofReal (finitePositivePartitionWeight p s N lam) else 0) =
      ENNReal.ofReal (finitePositiveInitialWeight p s N (x 0) *
        ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) := by
  have hterm (lam : Partition) :
      (if (∀ i : Fin (n + 1), columnLength lam i.val = x i) then
        ENNReal.ofReal (finitePositivePartitionWeight p s N lam) else 0) =
      ENNReal.ofReal (finitePositiveReweight p s N (x 0)) *
        (if (∀ i : Fin (n + 1), columnLength lam i.val = x i) then
          ENNReal.ofReal (partitionWeight p s lam) else 0) := by
    by_cases hmem : ∀ i : Fin (n + 1), columnLength lam i.val = x i
    · have hL : partitionLength lam = x 0 := by
        simpa only [Fin.val_zero, columnLength_zero_eq_length] using hmem 0
      rw [ite_eq_left hmem, ite_eq_left hmem, finitePositivePartitionWeight_reweight p hs,
        hL, ENNReal.ofReal_mul (finitePositiveReweight_nonneg p hs N (x 0))]
    · simp only [hmem, reduceIte, mul_zero]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, partitionWeight_cylinder_tsum p hs n x,
    ← ENNReal.ofReal_mul (finitePositiveReweight_nonneg p hs N (x 0)),
    ← mul_assoc, finitePositiveReweight_initialWeight p hs N]

/-- The positive histories of the literal finite singular weights. -/
theorem finiteSingularWeight_positiveColumn_cylinder {s : ℝ} (hs : -1 < s) (N n : ℕ)
    (x : Fin (n + 1) → ℕ) :
    (∑' k : IntegerSpectrum N,
      if (∀ i : Fin (n + 1), integerPositiveColumnLength k i.val = x i) then
        ENNReal.ofReal (finiteSingularWeight p s N k) else 0) =
      ENNReal.ofReal (finitePositiveInitialWeight p s N (x 0) *
        ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) := by
  have h := finiteSingularWeight_positivePartition_tsum p hs N
    (fun lam => ∀ i : Fin (n + 1), columnLength lam i.val = x i)
  simp only [positiveSpectrumPartition_columnLength] at h
  rw [h]
  convert finitePositivePartitionWeight_cylinder p hs N n x using 1
  apply tsum_congr
  intro lam
  split_ifs <;> rfl

/-- Positive integer columns agree with the extended-spectrum strict tail counts. -/
theorem spectrumTailCount_integerSpectrumParameter {N : ℕ} (k : IntegerSpectrum N)
    (i : ℕ) :
    spectrumTailCount (integerSpectrumParameter k) (i : ℤ) =
      integerPositiveColumnLength k i := by
  unfold spectrumTailCount integerPositiveColumnLength integerSpectrumParameter
  congr 1

/-- Theorem 3.5 for the actual finite Hua measure and actual singular numbers,
including the null singular-matrix exceptional set. -/
theorem finiteHua_positiveColumn_cylinder {s : ℝ} (hs : -1 < s) (N n : ℕ)
    (x : Fin (n + 1) → ℕ) :
    finiteHua p s N {Z | ∀ i : Fin (n + 1),
      spectrumTailCount (singularNumbers p N Z) (i.val : ℤ) = x i} =
      ENNReal.ofReal (finitePositiveInitialWeight p s N (x 0) *
        ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) := by
  change finiteHua p s N ((singularNumbers p N) ⁻¹'
    {k | ∀ i : Fin (n + 1), spectrumTailCount k (i.val : ℤ) = x i}) = _
  rw [finiteHua_singular_event_tsum p hs N]
  convert finiteSingularWeight_positiveColumn_cylinder p hs N n x using 1
  apply tsum_congr
  intro k
  simp only [Set.mem_ofPred_eq, spectrumTailCount_integerSpectrumParameter]

/-- The number of strictly positive singular exponents has the literal finite
initial law of Lemma 3.7. -/
theorem finiteHua_firstPositiveColumn {s : ℝ} (hs : -1 < s) (N y : ℕ) :
    finiteHua p s N {Z | spectrumTailCount (singularNumbers p N Z) 0 = y} =
      ENNReal.ofReal (finitePositiveInitialWeight p s N y) := by
  have hset : {Z : FinMat p N | ∀ i : Fin (0 + 1),
      spectrumTailCount (singularNumbers p N Z) (i.val : ℤ) = y} =
      {Z | spectrumTailCount (singularNumbers p N Z) 0 = y} := by
    ext Z
    change (∀ i : Fin (0 + 1),
      spectrumTailCount (singularNumbers p N Z) (i.val : ℤ) = y) ↔
        spectrumTailCount (singularNumbers p N Z) 0 = y
    constructor
    · intro h
      simpa only [Fin.val_zero, Nat.cast_zero] using h 0
    · intro h i
      have hi : i.val = 0 := by have := i.isLt; omega
      simpa only [hi, Nat.cast_zero] using h
  have h := finiteHua_positiveColumn_cylinder p hs N 0 (fun _ => y)
  rw [hset] at h
  simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h

/-- The finite positive-column distribution as its exact atomic measure. -/
def finitePositiveInitialMeasure (s : ℝ) (N : ℕ) : Measure ℕ :=
  Measure.sum (fun y => ENNReal.ofReal (finitePositiveInitialWeight p s N y) • Measure.dirac y)

omit [Fact p.Prime] in
@[simp] theorem finitePositiveInitialMeasure_singleton (s : ℝ) (N y : ℕ) :
    finitePositiveInitialMeasure p s N {y} =
      ENNReal.ofReal (finitePositiveInitialWeight p s N y) := by
  simp [finitePositiveInitialMeasure, Measure.sum_apply, Measure.smul_apply, Pi.single_apply]

omit [Fact p.Prime] in
theorem finitePositiveInitialWeight_summable (s : ℝ) (N : ℕ) :
    Summable (finitePositiveInitialWeight p s N) := by
  apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
  intro y hy
  have hny : ¬y ≤ N := by
    have hbound : ¬y < N + 1 := by simpa only [Finset.mem_range] using hy
    omega
  simp only [finitePositiveInitialWeight, hny, reduceIte]

instance finitePositiveInitialMeasure_isProbabilityMeasure (s : ℝ) [hs : Fact (-1 < s)]
    (N : ℕ) : IsProbabilityMeasure (finitePositiveInitialMeasure p s N) := by
  constructor
  simp only [finitePositiveInitialMeasure, Measure.sum_apply _ MeasurableSet.univ,
    Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (finitePositiveInitialWeight_nonneg p hs.out N)
    (finitePositiveInitialWeight_summable p s N), finitePositiveInitialWeight_tsum p hs.out N,
    ENNReal.ofReal_one]

/-- The actual first positive singular-column pushforward is the literal finite law. -/
theorem finiteHua_map_firstPositiveColumn {s : ℝ} (hs : -1 < s) (N : ℕ) :
    (finiteHua p s N).map (fun Z => spectrumTailCount (singularNumbers p N Z) 0) =
      finitePositiveInitialMeasure p s N := by
  apply Measure.ext_of_singleton
  intro y
  have hm : Measurable (fun Z : FinMat p N =>
      spectrumTailCount (singularNumbers p N Z) 0) :=
    (measurable_of_countable (fun k : DeltaN N => spectrumTailCount k 0)).comp
      (measurable_singularNumbers p N)
  rw [Measure.map_apply hm (measurableSet_singleton _), finitePositiveInitialMeasure_singleton]
  exact finiteHua_firstPositiveColumn p hs N y

/-- Finite intervals in the positive-column law have their literal finite sums. -/
theorem finitePositiveInitialMeasure_Iio {s : ℝ} (hs : -1 < s) (N K : ℕ) :
    finitePositiveInitialMeasure p s N (Set.Iio K) =
      ENNReal.ofReal (∑ y ∈ Finset.range K, finitePositiveInitialWeight p s N y) := by
  rw [finitePositiveInitialMeasure, Measure.sum_apply _ measurableSet_Iio]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iio, smul_eq_mul,
    Set.indicator_apply, Set.mem_Iio, mul_ite, Pi.one_apply, mul_one, mul_zero]
  rw [tsum_eq_sum (s := Finset.range K) (fun y hy => by
    have hny : ¬y < K := by simpa only [Finset.mem_range] using hy
    simp only [hny, reduceIte])]
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => finitePositiveInitialWeight_nonneg p hs N y)]
  apply Finset.sum_congr rfl
  intro y hy
  rw [ite_eq_left (Finset.mem_range.mp hy)]

end PadicHua
