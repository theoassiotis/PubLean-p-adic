module

public import LeanPadic.FiniteHua.PositiveLimit

/-! The finite nonnegative-count law of Theorem 3.4 and its estimates for
Proposition 3.8 of arXiv:2009.04762v2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The literal finite law of the number of nonnegative exponents. -/
def finiteTildeWeight (s : ℝ) (N x : ℕ) : ℝ :=
  if x ≤ N then
    (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
      ((p : ℝ) ^ (-((N - x : ℕ) : ℝ) ^ 2) /
        (qPochhammer (q p) (q p) x * qPochhammer (a p s) (q p) x *
          qPochhammer (q p) (q p) (N - x) ^ 2))
  else 0

/-- The negative-partition marginal before grouping its rows by length. -/
def finiteNegativePartitionWeight (s : ℝ) (N : ℕ) (mu : Partition) : ℝ :=
  if partitionLength mu ≤ N then
    ((huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) /
      (qPochhammer (q p) (q p) (N - partitionLength mu) *
        qPochhammer (a p s) (q p) (N - partitionLength mu))) * partitionCore p 0 mu
  else 0

/-- Sum the positive coordinate using the already proved stochastic finite row. -/
theorem signedPartitionCoreWeight_inner_positive_tsum {s : ℝ} (hs : -1 < s)
    (N : ℕ) (mu : Partition) :
    (∑' lam : Partition, if partitionLength lam + partitionLength mu ≤ N then
      ENNReal.ofReal (signedPartitionCoreWeight p s N lam mu) else 0) =
      ENNReal.ofReal (finiteNegativePartitionWeight p s N mu) := by
  let C := huaConstant p s N * qPochhammer (q p) (q p) N ^ 2
  have hC : 0 ≤ C := mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _)
  by_cases hL : partitionLength mu ≤ N
  · simp only [finiteNegativePartitionWeight, hL, reduceIte]
    have hterm (lam : Partition) :
        (if partitionLength lam + partitionLength mu ≤ N then
          ENNReal.ofReal (signedPartitionCoreWeight p s N lam mu) else 0) =
        ENNReal.ofReal (C * partitionCore p 0 mu) *
          ((if partitionLength lam ≤ N - partitionLength mu then
            ENNReal.ofReal ((qPochhammer (q p) (q p)
              (N - partitionLength mu - partitionLength lam))⁻¹) else 0) *
            ENNReal.ofReal (partitionCore p s lam)) := by
      by_cases hlam : partitionLength lam ≤ N - partitionLength mu
      · have hsum : partitionLength lam + partitionLength mu ≤ N := by omega
        rw [ite_eq_left hsum, ite_eq_left hlam,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (q_pochhammer_pos p _).le),
          ← ENNReal.ofReal_mul (mul_nonneg hC (partitionCore_pos p 0 mu).le)]
        congr 1
        unfold signedPartitionCoreWeight
        change C * (partitionCore p s lam * partitionCore p 0 mu) /
          qPochhammer (q p) (q p) (N - (partitionLength lam + partitionLength mu)) = _
        rw [Nat.sub_sub, Nat.add_comm (partitionLength mu)]
        ring
      · have hsum : ¬partitionLength lam + partitionLength mu ≤ N := by omega
        simp only [hsum, hlam, reduceIte, zero_mul, mul_zero]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, partitionCore_bounded_tsum p hs,
      ← ENNReal.ofReal_mul (mul_nonneg hC (partitionCore_pos p 0 mu).le)]
    congr 1
    ring
  · have hterm (lam : Partition) :
        ¬partitionLength lam + partitionLength mu ≤ N := by omega
    simp only [hL, hterm, reduceIte, tsum_zero, finiteNegativePartitionWeight,
      ENNReal.ofReal_zero]

/-- The exact signed law marginalized to its negative partition. -/
theorem signedPartitionCoreWeight_negative_marginal {s : ℝ} (hs : -1 < s)
    (N : ℕ) (B : Partition → Prop) :
    (∑' lam : SignedPartitionPair N, if B lam.val.2 then
      ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) else 0) =
      ∑' mu : Partition, if B mu then
        ENNReal.ofReal (finiteNegativePartitionWeight p s N mu) else 0 := by
  let S : Set (Partition × Partition) :=
    {lam | partitionLength lam.1 + partitionLength lam.2 ≤ N}
  let e : SignedPartitionPair N ≃ S :=
    { toFun := fun lam => ⟨lam.val, by exact lam.property⟩
      invFun := fun lam => ⟨lam.val, by exact lam.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑' lam : S, if B lam.val.2 then
        ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) else 0 :=
      e.tsum_eq _
    _ = ∑' lam : Partition × Partition,
        if partitionLength lam.1 + partitionLength lam.2 ≤ N then
          (if B lam.2 then ENNReal.ofReal
            (signedPartitionCoreWeight p s N lam.1 lam.2) else 0) else 0 := by
      rw [tsum_subtype S (fun lam => if B lam.2 then
        ENNReal.ofReal (signedPartitionCoreWeight p s N lam.1 lam.2) else 0)]
      apply tsum_congr
      intro lam
      simp only [S, Set.indicator_apply, Set.mem_ofPred_eq]
    _ = _ := by
      rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
      apply tsum_congr
      intro mu
      by_cases hB : B mu
      · simp only [hB, reduceIte]
        exact signedPartitionCoreWeight_inner_positive_tsum p hs N mu
      · simp only [hB, reduceIte, ite_self, tsum_zero]

/-- Proposition 3.1 marginalized to any negative-partition event. -/
theorem finiteSingularWeight_negativePartition_tsum {s : ℝ} (hs : -1 < s)
    (N : ℕ) (B : Partition → Prop) :
    (∑' k : IntegerSpectrum N, if B (negativeSpectrumPartition k) then
      ENNReal.ofReal (finiteSingularWeight p s N k) else 0) =
      ∑' mu : Partition, if B mu then
        ENNReal.ofReal (finiteNegativePartitionWeight p s N mu) else 0 := by
  rw [← (integerSpectrumSignedPairEquiv N).symm.tsum_eq]
  calc
    _ = ∑' lam : SignedPartitionPair N, if B lam.val.2 then
        ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) else 0 := by
      apply tsum_congr
      intro lam
      change (if B (negativeSpectrumPartition (signedPairIntegerSpectrum lam)) then
        ENNReal.ofReal (finiteSingularWeight p s N (signedPairIntegerSpectrum lam)) else 0) = _
      rw [negativeSpectrumPartition_signedPairIntegerSpectrum, finiteSingularWeight_signedPair]
      rfl
    _ = _ := signedPartitionCoreWeight_negative_marginal p hs N B

/-- The exact negative-length marginal, including the finite cutoff. -/
theorem finiteNegativePartitionWeight_length_tsum {s : ℝ} (hs : -1 < s)
    (N b : ℕ) :
    (∑' mu : Partition, if partitionLength mu = b then
      ENNReal.ofReal (finiteNegativePartitionWeight p s N mu) else 0) =
      if b ≤ N then ENNReal.ofReal
        ((huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
          ((p : ℝ) ^ (-(b : ℝ) ^ 2) /
            (qPochhammer (q p) (q p) (N - b) * qPochhammer (a p s) (q p) (N - b) *
              qPochhammer (q p) (q p) b ^ 2))) else 0 := by
  have heq : (∑' mu : Partition, if partitionLength mu = b then
      ENNReal.ofReal (finiteNegativePartitionWeight p s N mu) else 0) =
      ∑' mu : partitionLength ⁻¹' {b},
        ENNReal.ofReal (finiteNegativePartitionWeight p s N mu.val) := by
    rw [tsum_subtype (partitionLength ⁻¹' {b})
      (fun mu => ENNReal.ofReal (finiteNegativePartitionWeight p s N mu))]
    apply tsum_congr
    intro mu
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  by_cases hb : b ≤ N
  · rw [ite_eq_left hb]
    have hC : 0 ≤ (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) /
        (qPochhammer (q p) (q p) (N - b) * qPochhammer (a p s) (q p) (N - b)) :=
      div_nonneg (mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _))
        (mul_nonneg (q_pochhammer_pos p _).le (a_pochhammer_pos p hs _).le)
    calc
      _ = ENNReal.ofReal ((huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) /
          (qPochhammer (q p) (q p) (N - b) * qPochhammer (a p s) (q p) (N - b))) *
          ∑' mu : partitionLength ⁻¹' {b}, ENNReal.ofReal (partitionCore p 0 mu.val) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro mu
        have hL : partitionLength mu.val = b := mu.property
        simp only [finiteNegativePartitionWeight, hL, hb, reduceIte]
        exact ENNReal.ofReal_mul hC
      _ = _ := by
        rw [partitionCore_length_tsum p (by norm_num : (-1 : ℝ) < 0),
          a_zero_eq_q, zero_mul, sub_zero, ← ENNReal.ofReal_mul hC]
        congr 1
        ring
  · rw [ite_eq_right hb]
    apply ENNReal.tsum_eq_zero.mpr
    intro mu
    have hL : partitionLength mu.val = b := mu.property
    simp only [finiteNegativePartitionWeight, hL, hb, reduceIte, ENNReal.ofReal_zero]

/-- Extended finite spectra have a literal nonnegative-entry count. -/
def spectrumNonnegativeCount {N : ℕ} (k : DeltaN N) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => (0 : Exponent) ≤ k.val j)).card

theorem spectrumNonnegativeCount_integerSpectrumParameter {N : ℕ} (k : IntegerSpectrum N) :
    spectrumNonnegativeCount (integerSpectrumParameter k) =
      N - partitionLength (negativeSpectrumPartition k) := by
  rw [negativeSpectrumPartition_length_eq_card]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun j => k.val j < 0)
  have heq : (Finset.univ.filter (fun j : Fin N => ¬k.val j < 0)).card =
      spectrumNonnegativeCount (integerSpectrumParameter k) := by
    unfold spectrumNonnegativeCount integerSpectrumParameter
    congr 1
    apply Finset.filter_congr
    intro j hj
    simp only [not_lt]
    change (0 : ℤ) ≤ k.val j ↔ ((0 : ℤ) : Exponent) ≤ (k.val j : Exponent)
    exact WithBot.coe_le_coe.symm
  rw [heq, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Exact Theorem 3.4 first-count law for the actual finite Hua measure. -/
theorem finiteHua_nonnegativeCount {s : ℝ} (hs : -1 < s) (N x : ℕ) :
    finiteHua p s N {Z | spectrumNonnegativeCount (singularNumbers p N Z) = x} =
      ENNReal.ofReal (finiteTildeWeight p s N x) := by
  change finiteHua p s N ((singularNumbers p N) ⁻¹'
    {k | spectrumNonnegativeCount k = x}) = _
  rw [finiteHua_singular_event_tsum p hs N]
  simp only [Set.mem_ofPred_eq, spectrumNonnegativeCount_integerSpectrumParameter]
  have hmarg := finiteSingularWeight_negativePartition_tsum p hs N
    (fun mu => N - partitionLength mu = x)
  have hsum : (∑' k : IntegerSpectrum N,
      if N - partitionLength (negativeSpectrumPartition k) = x then
        ENNReal.ofReal (finiteSingularWeight p s N k) else 0) =
      ∑' mu : Partition, if N - partitionLength mu = x then
        ENNReal.ofReal (finiteNegativePartitionWeight p s N mu) else 0 := by
    convert hmarg using 1 <;> apply tsum_congr <;> intro k <;> split_ifs <;> rfl
  rw [hsum]
  by_cases hx : x ≤ N
  · have heq : (∑' mu : Partition, if N - partitionLength mu = x then
        ENNReal.ofReal (finiteNegativePartitionWeight p s N mu) else 0) =
        ∑' mu : Partition, if partitionLength mu = N - x then
          ENNReal.ofReal (finiteNegativePartitionWeight p s N mu) else 0 := by
      apply tsum_congr
      intro mu
      by_cases hL : partitionLength mu ≤ N
      · have hi : (N - partitionLength mu = x) ↔ (partitionLength mu = N - x) := by omega
        simp only [hi]
      · simp only [finiteNegativePartitionWeight, hL, reduceIte, ENNReal.ofReal_zero, ite_self]
    rw [heq, finiteNegativePartitionWeight_length_tsum p hs N,
      ite_eq_left (Nat.sub_le N x), finiteTildeWeight, ite_eq_left hx,
      Nat.sub_sub_self hx]
  · have hterm (mu : Partition) : ¬N - partitionLength mu = x := by omega
    simp only [hterm, reduceIte, tsum_zero, finiteTildeWeight, hx, ENNReal.ofReal_zero]

theorem finiteTildeWeight_nonneg {s : ℝ} (hs : -1 < s) (N x : ℕ) :
    0 ≤ finiteTildeWeight p s N x := by
  unfold finiteTildeWeight
  split_ifs
  · exact mul_nonneg (mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _))
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        (mul_nonneg (mul_nonneg (q_pochhammer_pos p x).le (a_pochhammer_pos p hs x).le)
          (sq_nonneg _)))
  · rfl

/-- A finite uniform constant for the Gaussian lower-count estimate. -/
def finiteTildeBound (s : ℝ) : ℝ :=
  (qPochhammerInf (q p) (q p) ^ 3 * qPochhammerInf (a p s) (q p) ^ 2)⁻¹

theorem finiteTildeBound_pos {s : ℝ} (hs : -1 < s) : 0 < finiteTildeBound p s := by
  exact inv_pos.mpr (mul_pos (pow_pos (qPochhammerInf_pos (q_pos p).le
    (q_lt_one p) (q_pos p).le (q_lt_one p)) 3)
    (pow_pos (hua_pochhammer_converges_positive p hs).2 2))

/-- The literal finite initial law has a Gaussian bound uniform in `N` and `x`. -/
theorem finiteTildeWeight_le_gaussian {s : ℝ} (hs : -1 < s) (N x : ℕ) :
    finiteTildeWeight p s N x ≤
      finiteTildeBound p s * (p : ℝ) ^ (-((N - x : ℕ) : ℝ) ^ 2) := by
  let Q := qPochhammer (q p) (q p)
  let A := qPochhammer (a p s) (q p)
  let Qinf := qPochhammerInf (q p) (q p)
  let Ainf := qPochhammerInf (a p s) (q p)
  have hQi : 0 < Qinf := qPochhammerInf_pos (q_pos p).le (q_lt_one p)
    (q_pos p).le (q_lt_one p)
  have hAi : 0 < Ainf := (hua_pochhammer_converges_positive p hs).2
  have hQ (j : ℕ) : Qinf ≤ Q j ∧ Q j ≤ 1 :=
    qPochhammerInf_le_partial_le_one (q_pos p).le (q_lt_one p) (q_pos p).le (q_lt_one p) j
  have hA (j : ℕ) : Ainf ≤ A j ∧ A j ≤ 1 :=
    qPochhammerInf_le_partial_le_one (a_pos p s).le (a_lt_one p hs)
      (q_pos p).le (q_lt_one p) j
  have hQp (j : ℕ) : 0 < Q j := q_pochhammer_pos p j
  have hAp (j : ℕ) : 0 < A j := a_pochhammer_pos p hs j
  have hAsq : A N ^ 2 ≤ 1 := by nlinarith [(hAp N).le, (hA N).2]
  have hQsq : Q N ^ 2 ≤ 1 := by nlinarith [(hQp N).le, (hQ N).2]
  have hnum : A N ^ 2 * Q N ^ 2 ≤ 1 := by
    calc
      _ ≤ A N ^ 2 * 1 := mul_le_mul_of_nonneg_left hQsq (sq_nonneg _)
      _ ≤ 1 := by simpa only [mul_one] using hAsq
  have hC : huaConstant p s N * Q N ^ 2 ≤ 1 / Ainf := by
    calc
      _ = (A N ^ 2 * Q N ^ 2) / A (2 * N) := by unfold huaConstant; ring
      _ ≤ 1 / A (2 * N) := div_le_div_of_nonneg_right hnum (hAp _).le
      _ ≤ 1 / Ainf := one_div_le_one_div_of_le hAi (hA _).1
  have hden : Qinf ^ 3 * Ainf ≤ Q x * A x * Q (N - x) ^ 2 := by
    calc
      _ = (Qinf * Ainf) * Qinf ^ 2 := by ring
      _ ≤ (Q x * A x) * Q (N - x) ^ 2 :=
        mul_le_mul (mul_le_mul (hQ x).1 (hA x).1 hAi.le (hQp x).le)
          (pow_le_pow_left₀ hQi.le (hQ (N - x)).1 2)
          (sq_nonneg _) (mul_nonneg (hQp x).le (hAp x).le)
  have hE : 0 ≤ (p : ℝ) ^ (-((N - x : ℕ) : ℝ) ^ 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg p) _
  by_cases hx : x ≤ N
  · simp only [finiteTildeWeight, hx, reduceIte]
    change (huaConstant p s N * Q N ^ 2) *
      ((p : ℝ) ^ (-((N - x : ℕ) : ℝ) ^ 2) / (Q x * A x * Q (N - x) ^ 2)) ≤
      (Qinf ^ 3 * Ainf ^ 2)⁻¹ * (p : ℝ) ^ (-((N - x : ℕ) : ℝ) ^ 2)
    calc
      _ ≤ (1 / Ainf) * ((p : ℝ) ^ (-((N - x : ℕ) : ℝ) ^ 2) /
          (Qinf ^ 3 * Ainf)) :=
        mul_le_mul hC (div_le_div_of_nonneg_left hE (mul_pos (pow_pos hQi 3) hAi) hden)
          (div_nonneg hE (mul_nonneg (mul_nonneg (hQp x).le (hAp x).le) (sq_nonneg _)))
          (div_nonneg zero_le_one hAi.le)
      _ = _ := by ring
  · simp only [finiteTildeWeight, hx, reduceIte]
    exact mul_nonneg (finiteTildeBound_pos p hs).le hE

/-- A weaker geometric bound already suffices for all fixed lower-count tails. -/
theorem finiteTildeWeight_le_geometric {s : ℝ} (hs : -1 < s) (N x : ℕ) :
    finiteTildeWeight p s N x ≤ finiteTildeBound p s * q p ^ (N - x) := by
  apply (finiteTildeWeight_le_gaussian p hs N x).trans
  apply mul_le_mul_of_nonneg_left _ (finiteTildeBound_pos p hs).le
  simpa only [zero_mul, sub_zero, a_zero_eq_q] using
    initial_energy_le_geometric p 0 (N - x)

/-- Every fixed lower-count atom is summable in the matrix dimension. -/
theorem finiteTildeWeight_summable_dimension {s : ℝ} (hs : -1 < s) (x : ℕ) :
    Summable (fun N : ℕ => finiteTildeWeight p s N x) := by
  apply (summable_nat_add_iff x).mp
  apply ((summable_geometric_of_lt_one (q_pos p).le (q_lt_one p)).mul_left
    (finiteTildeBound p s)).of_nonneg_of_le
  · intro N
    exact finiteTildeWeight_nonneg p hs (N + x) x
  · intro N
    simpa only [Nat.add_sub_cancel] using finiteTildeWeight_le_geometric p hs (N + x) x

/-- The actual nonnegative count distribution as an exact atomic measure. -/
def finiteTildeMeasure (s : ℝ) (N : ℕ) : Measure ℕ :=
  Measure.sum (fun x => ENNReal.ofReal (finiteTildeWeight p s N x) • Measure.dirac x)

theorem finiteHua_map_nonnegativeCount {s : ℝ} (hs : -1 < s) (N : ℕ) :
    (finiteHua p s N).map (fun Z => spectrumNonnegativeCount (singularNumbers p N Z)) =
      finiteTildeMeasure p s N := by
  apply Measure.ext_of_singleton
  intro x
  have hm : Measurable (fun Z : FinMat p N =>
      spectrumNonnegativeCount (singularNumbers p N Z)) :=
    (measurable_of_countable (fun k : DeltaN N => spectrumNonnegativeCount k)).comp
      (measurable_singularNumbers p N)
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  rw [show finiteTildeMeasure p s N {x} = ENNReal.ofReal (finiteTildeWeight p s N x) by
    exact Measure.sum_smul_dirac_singleton]
  change finiteHua p s N {Z | spectrumNonnegativeCount (singularNumbers p N Z) = x} = _
  exact finiteHua_nonnegativeCount p hs N x

/-- The actual probability of fewer than `j` nonnegative exponents. -/
theorem finiteHua_nonnegativeCount_lt {s : ℝ} (hs : -1 < s) (N j : ℕ) :
    finiteHua p s N {Z | spectrumNonnegativeCount (singularNumbers p N Z) < j} =
      ENNReal.ofReal (∑ x ∈ Finset.range j, finiteTildeWeight p s N x) := by
  have hm : Measurable (fun Z : FinMat p N =>
      spectrumNonnegativeCount (singularNumbers p N Z)) :=
    (measurable_of_countable (fun k : DeltaN N => spectrumNonnegativeCount k)).comp
      (measurable_singularNumbers p N)
  change finiteHua p s N ((fun Z => spectrumNonnegativeCount (singularNumbers p N Z)) ⁻¹'
    Set.Iio j) = _
  rw [← Measure.map_apply hm measurableSet_Iio, finiteHua_map_nonnegativeCount p hs N,
    finiteTildeMeasure, Measure.sum_apply _ measurableSet_Iio]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iio, smul_eq_mul,
    Set.indicator_apply, Set.mem_Iio, mul_ite, Pi.one_apply, mul_one, mul_zero]
  rw [tsum_eq_sum (s := Finset.range j) (fun x hx => by
    have hnx : ¬x < j := by simpa only [Finset.mem_range] using hx
    simp only [hnx, reduceIte])]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => finiteTildeWeight_nonneg p hs N x)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [ite_eq_left (Finset.mem_range.mp hx)]

/-- The real lower-count probabilities are summable in the dimension. -/
theorem finiteTildeWeight_lower_summable {s : ℝ} (hs : -1 < s) (j : ℕ) :
    Summable (fun N : ℕ => ∑ x ∈ Finset.range j, finiteTildeWeight p s N x) := by
  induction j with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
  | succ j ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (finiteTildeWeight_summable_dimension p hs j)

/-- Fewer than any fixed number of nonnegative exponents has vanishing probability. -/
theorem tendsto_finiteHua_nonnegativeCount_lt {s : ℝ} (hs : -1 < s) (j : ℕ) :
    Tendsto (fun N : ℕ => finiteHua p s N
      {Z | spectrumNonnegativeCount (singularNumbers p N Z) < j}) atTop (𝓝 0) := by
  simp_rw [finiteHua_nonnegativeCount_lt p hs]
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (finiteTildeWeight_lower_summable p hs j).tendsto_atTop_zero
  rw [ENNReal.ofReal_zero] at hlim
  exact hlim.congr' (Eventually.of_forall (fun _ => rfl))

/-- Stronger summability form used in Borel–Cantelli support arguments. -/
theorem tsum_finiteHua_nonnegativeCount_lt_ne_top {s : ℝ} (hs : -1 < s) (j : ℕ) :
    (∑' N : ℕ, finiteHua p s N
      {Z | spectrumNonnegativeCount (singularNumbers p N Z) < j}) ≠ ∞ := by
  simp_rw [finiteHua_nonnegativeCount_lt p hs]
  exact (finiteTildeWeight_lower_summable p hs j).tsum_ofReal_ne_top

end PadicHua
