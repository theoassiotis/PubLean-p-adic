module

public import LeanPadic.FiniteHua.NegativeColumns

/-! Joint finite positive and negative column histories in Theorems 3.4–3.5
of arXiv:2009.04762v2, printed pp.12–14. The initial counts are coupled;
after their first source steps, the two column tails use P^(s) and P^(0). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The infinite partition initial weight with its common infinite product removed. -/
def jointColumnCoreInitial (s : ℝ) (a : ℕ) : ℝ :=
  (p : ℝ) ^ (-(a : ℝ) ^ 2 - s * a) /
    (qPochhammer (q p) (q p) a * qPochhammer (PadicHua.a p s) (q p) a)

theorem jointColumnCoreInitial_nonneg {s : ℝ} (hs : -1 < s) (a : ℕ) :
    0 ≤ jointColumnCoreInitial p s a :=
  div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    (mul_nonneg (q_pochhammer_pos p a).le (a_pochhammer_pos p hs a).le)

/-- The actual core cylinder sum, with its literal initial factor and all transition factors. -/
theorem jointColumn_partitionCore_cylinder {s : ℝ} (hs : -1 < s) (n : ℕ)
    (x : Fin (n + 1) → ℕ) :
    (∑' lam : Partition, if (∀ i : Fin (n + 1), columnLength lam i.val = x i) then
      ENNReal.ofReal (partitionCore p s lam) else 0) =
      ENNReal.ofReal (jointColumnCoreInitial p s (x 0) *
        ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) := by
  have hI := (hua_pochhammer_converges_positive p hs).2
  have hprod : 0 ≤ ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ) :=
    Finset.prod_nonneg (fun i _ => transitionWeight_nonneg p hs _ _)
  apply (ENNReal.mul_left_inj (ENNReal.ofReal_ne_zero_iff.mpr hI) ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.tsum_mul_right]
  calc
    _ = ∑' lam : Partition, if (∀ i : Fin (n + 1), columnLength lam i.val = x i) then
        ENNReal.ofReal (partitionWeight p s lam) else 0 := by
      apply tsum_congr
      intro lam
      by_cases h : ∀ i : Fin (n + 1), columnLength lam i.val = x i
      · rw [ite_eq_left h, ite_eq_left h, ← ENNReal.ofReal_mul (partitionCore_pos p s lam).le,
          ← partitionWeight_eq_core_mul]
      · simp only [h, reduceIte, zero_mul]
    _ = ENNReal.ofReal (initialWeight p s (x 0) *
        ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) :=
      partitionWeight_cylinder_tsum p hs n x
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (jointColumnCoreInitial_nonneg p hs _) hprod)]
      congr 1
      unfold initialWeight jointColumnCoreInitial
      ring

/-- The exact coupled initial law of strictly positive and strictly negative counts. -/
def finiteJointColumnInitialWeight (s : ℝ) (N a b : ℕ) : ℝ :=
  if a + b ≤ N then
    (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
      ((p : ℝ) ^ (-(a : ℝ) ^ 2 - s * a) /
        (qPochhammer (q p) (q p) a * qPochhammer (PadicHua.a p s) (q p) a)) *
      ((p : ℝ) ^ (-(b : ℝ) ^ 2) / qPochhammer (q p) (q p) b ^ 2) /
      qPochhammer (q p) (q p) (N - (a + b))
  else 0

/-- The finite dimension reweighting depends only on the two actual initial counts. -/
def jointColumnPrefactor (s : ℝ) (N a b : ℕ) : ℝ :=
  if a + b ≤ N then
    (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) /
      qPochhammer (q p) (q p) (N - (a + b)) else 0

theorem jointColumnPrefactor_nonneg {s : ℝ} (hs : -1 < s) (N a b : ℕ) :
    0 ≤ jointColumnPrefactor p s N a b := by
  unfold jointColumnPrefactor
  split_ifs
  · exact div_nonneg (mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _))
      (q_pochhammer_pos p _).le
  · exact le_rfl

omit [Fact p.Prime] in
theorem finiteJointColumnInitialWeight_core (s : ℝ) (N a b : ℕ) :
    finiteJointColumnInitialWeight p s N a b =
      jointColumnPrefactor p s N a b * jointColumnCoreInitial p s a * jointColumnCoreInitial p 0 b := by
  unfold finiteJointColumnInitialWeight jointColumnPrefactor jointColumnCoreInitial
  simp only [a_zero_eq_q, zero_mul, sub_zero]
  split_ifs <;> ring

theorem jointColumn_signedCore_ofReal {s : ℝ} (hs : -1 < s) (N : ℕ) (lam mu : Partition) :
    ENNReal.ofReal (signedPartitionCoreWeight p s N lam mu) =
      ENNReal.ofReal ((huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) /
        qPochhammer (q p) (q p) (N - (partitionLength lam + partitionLength mu))) *
      ENNReal.ofReal (partitionCore p s lam) * ENNReal.ofReal (partitionCore p 0 mu) := by
  rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _))
      (q_pochhammer_pos p _).le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg
      (mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _)) (q_pochhammer_pos p _).le)
      (partitionCore_pos p s lam).le)]
  congr 1
  unfold signedPartitionCoreWeight
  ring

/-- The joint actual signed-partition cylinder has a coupled initial factor and independent tail factors. -/
theorem signedPartitionCoreWeight_jointColumn_cylinder {s : ℝ} (hs : -1 < s)
    (N n m : ℕ) (x : Fin (n + 1) → ℕ) (y : Fin (m + 1) → ℕ) :
    (∑' lam : SignedPartitionPair N, if
      (∀ i : Fin (n + 1), columnLength lam.val.1 i.val = x i) ∧
      (∀ i : Fin (m + 1), columnLength lam.val.2 i.val = y i) then
      ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) else 0) =
      ENNReal.ofReal (finiteJointColumnInitialWeight p s N (x 0) (y 0) *
        (∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) *
        (∏ i : Fin m, transitionWeight p 0 (y i.castSucc) (y i.succ))) := by
  let B := fun lam : Partition => ∀ i : Fin (n + 1), columnLength lam i.val = x i
  let D := fun mu : Partition => ∀ i : Fin (m + 1), columnLength mu i.val = y i
  let c := ENNReal.ofReal (jointColumnPrefactor p s N (x 0) (y 0))
  have hterm (lam mu : Partition) :
      (if partitionLength lam + partitionLength mu ≤ N then
        (if B lam ∧ D mu then ENNReal.ofReal (signedPartitionCoreWeight p s N lam mu) else 0)
      else 0) = c * (if B lam then ENNReal.ofReal (partitionCore p s lam) else 0) *
        (if D mu then ENNReal.ofReal (partitionCore p 0 mu) else 0) := by
    by_cases hB : B lam
    · by_cases hD : D mu
      · have hL : partitionLength lam = x 0 := by
          simpa only [Fin.val_zero, columnLength_zero_eq_length] using hB 0
        have hM : partitionLength mu = y 0 := by
          simpa only [Fin.val_zero, columnLength_zero_eq_length] using hD 0
        simp only [hB, hD, and_self, ite_true]
        by_cases hsum : x 0 + y 0 ≤ N
        · simp only [hL, hM, hsum, ite_true, c, jointColumnPrefactor]
          rw [jointColumn_signedCore_ofReal p hs, hL, hM]
        · simp only [hL, hM, hsum, ite_false, c, jointColumnPrefactor, ENNReal.ofReal_zero, zero_mul]
      · simp only [hD, and_false, ite_false, ite_self, mul_zero]
    · simp only [hB, false_and, ite_false, ite_self, mul_zero, zero_mul]
  have heq : (∑' lam : SignedPartitionPair N, if B lam.val.1 ∧ D lam.val.2 then
      ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) else 0) =
      c * (∑' lam : Partition, if B lam then ENNReal.ofReal (partitionCore p s lam) else 0) *
        (∑' mu : Partition, if D mu then ENNReal.ofReal (partitionCore p 0 mu) else 0) := by
    let S : Set (Partition × Partition) :=
      {lam | partitionLength lam.1 + partitionLength lam.2 ≤ N}
    let e : SignedPartitionPair N ≃ S :=
      { toFun := fun lam => ⟨lam.val, lam.property⟩
        invFun := fun lam => ⟨lam.val, lam.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    trans (∑' lam : S, if B lam.val.1 ∧ D lam.val.2 then
      ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) else 0)
    · exact e.tsum_eq (fun lam : S => if B lam.val.1 ∧ D lam.val.2 then
        ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) else 0)
    rw [tsum_subtype S (fun lam => if B lam.1 ∧ D lam.2 then
      ENNReal.ofReal (signedPartitionCoreWeight p s N lam.1 lam.2) else 0)]
    simp only [S, Set.indicator_apply, Set.mem_ofPred_eq]
    simp_rw [hterm]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  change (∑' lam : SignedPartitionPair N, if B lam.val.1 ∧ D lam.val.2 then
    ENNReal.ofReal (signedPartitionCoreWeight p s N lam.val.1 lam.val.2) else 0) = _
  rw [heq]
  dsimp only [B, D]
  rw [jointColumn_partitionCore_cylinder p hs,
    jointColumn_partitionCore_cylinder p (by norm_num : (-1 : ℝ) < 0)]
  dsimp only [c]
  have hprod : 0 ≤ ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ) :=
    Finset.prod_nonneg (fun i _ => transitionWeight_nonneg p hs _ _)
  rw [← ENNReal.ofReal_mul (jointColumnPrefactor_nonneg p hs N (x 0) (y 0)),
    ← ENNReal.ofReal_mul (mul_nonneg (jointColumnPrefactor_nonneg p hs N (x 0) (y 0))
      (mul_nonneg (jointColumnCoreInitial_nonneg p hs _) hprod))]
  congr 1
  rw [finiteJointColumnInitialWeight_core]
  ring

/-- The joint positive/negative histories of the actual finite singular weights. -/
theorem finiteSingularWeight_jointColumn_cylinder {s : ℝ} (hs : -1 < s)
    (N n m : ℕ) (x : Fin (n + 1) → ℕ) (y : Fin (m + 1) → ℕ) :
    (∑' k : IntegerSpectrum N, if
      (∀ i : Fin (n + 1), integerPositiveColumnLength k i.val = x i) ∧
      (∀ i : Fin (m + 1), integerNegativeColumnLength k i.val = y i) then
      ENNReal.ofReal (finiteSingularWeight p s N k) else 0) =
      ENNReal.ofReal (finiteJointColumnInitialWeight p s N (x 0) (y 0) *
        (∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) *
        (∏ i : Fin m, transitionWeight p 0 (y i.castSucc) (y i.succ))) := by
  rw [← (integerSpectrumSignedPairEquiv N).symm.tsum_eq]
  convert signedPartitionCoreWeight_jointColumn_cylinder p hs N n m x y using 1
  apply tsum_congr
  intro lam
  change (if (∀ i : Fin (n + 1), integerPositiveColumnLength (signedPairIntegerSpectrum lam) i.val = x i) ∧
      (∀ i : Fin (m + 1), integerNegativeColumnLength (signedPairIntegerSpectrum lam) i.val = y i) then
      ENNReal.ofReal (finiteSingularWeight p s N (signedPairIntegerSpectrum lam)) else 0) = _
  simp only [← positiveSpectrumPartition_columnLength, ← negativeSpectrumPartition_columnLength,
    positiveSpectrumPartition_signedPairIntegerSpectrum, negativeSpectrumPartition_signedPairIntegerSpectrum,
    finiteSingularWeight_signedPair]
  rfl

/-- Full joint finite-history law for the actual finite Hua measure and actual singular numbers. -/
theorem finiteHua_jointColumn_cylinder {s : ℝ} (hs : -1 < s)
    (N n m : ℕ) (x : Fin (n + 1) → ℕ) (y : Fin (m + 1) → ℕ) :
    finiteHua p s N {Z |
      (∀ i : Fin (n + 1), spectrumTailCount (singularNumbers p N Z) (i.val : ℤ) = x i) ∧
      (∀ i : Fin (m + 1), spectrumNegativeColumnCount (singularNumbers p N Z) i.val = y i)} =
      ENNReal.ofReal (finiteJointColumnInitialWeight p s N (x 0) (y 0) *
        (∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) *
        (∏ i : Fin m, transitionWeight p 0 (y i.castSucc) (y i.succ))) := by
  change finiteHua p s N ((singularNumbers p N) ⁻¹' {k |
    (∀ i : Fin (n + 1), spectrumTailCount k (i.val : ℤ) = x i) ∧
    (∀ i : Fin (m + 1), spectrumNegativeColumnCount k i.val = y i)}) = _
  rw [finiteHua_singular_event_tsum p hs N]
  convert finiteSingularWeight_jointColumn_cylinder p hs N n m x y using 1
  apply tsum_congr
  intro k
  simp only [Set.mem_ofPred_eq, spectrumTailCount_integerSpectrumParameter,
    spectrumNegativeColumnCount_integerSpectrumParameter]

/-- The coupled count law is the source Theorem 3.4 initial law followed by its first positive step. -/
theorem finiteJointColumnInitialWeight_source34 {s : ℝ} (hs : -1 < s)
    (N a b : ℕ) (hab : a + b ≤ N) :
    finiteJointColumnInitialWeight p s N a b =
      finiteTildeWeight p s N (N - b) * transitionWeight p s (N - b) a := by
  have ha : a ≤ N - b := by omega
  have hb : b ≤ N := by omega
  rw [finiteJointColumnInitialWeight, ite_eq_left hab, finiteTildeWeight,
    ite_eq_left (Nat.sub_le N b), Nat.sub_sub_self hb, transitionWeight, ite_eq_left ha]
  have hgap : N - b - a = N - (a + b) := by omega
  rw [hgap]
  field_simp [ne_of_gt (q_pochhammer_pos p (N - b)),
    ne_of_gt (a_pochhammer_pos p hs (N - b)), ne_of_gt (q_pochhammer_pos p a),
    ne_of_gt (a_pochhammer_pos p hs a), ne_of_gt (q_pochhammer_pos p b),
    ne_of_gt (q_pochhammer_pos p (N - (a + b)))]

/-- The coupled count law is the reflected Theorem 3.5 initial law followed by its first negative step. -/
theorem finiteJointColumnInitialWeight_source35 {s : ℝ} (hs : -1 < s)
    (N a b : ℕ) (hab : a + b ≤ N) :
    finiteJointColumnInitialWeight p s N a b =
      finitePositiveInitialWeight p s N a * transitionWeight p 0 (N - a) b := by
  have ha : a ≤ N := by omega
  have hb : b ≤ N - a := by omega
  rw [finiteJointColumnInitialWeight, ite_eq_left hab, finitePositiveInitialWeight, ite_eq_left ha,
    transitionWeight, ite_eq_left hb]
  simp only [a_zero_eq_q, zero_mul, sub_zero]
  have hgap : N - a - b = N - (a + b) := by omega
  rw [hgap]
  field_simp [ne_of_gt (q_pochhammer_pos p (N - a)), ne_of_gt (q_pochhammer_pos p a),
    ne_of_gt (a_pochhammer_pos p hs a), ne_of_gt (q_pochhammer_pos p b),
    ne_of_gt (q_pochhammer_pos p (N - (a + b)))]

/-- The source pi_N(x) formula in its literal nonpositive-count index x. -/
def finiteJointSourcePiWeight (s : ℝ) (N x : ℕ) : ℝ :=
  if x ≤ N then
    (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
      ((p : ℝ) ^ (-((N - x : ℕ) : ℝ) ^ 2 - s * ((N - x : ℕ) : ℝ)) /
        (qPochhammer (q p) (q p) x ^ 2 * qPochhammer (q p) (q p) (N - x) *
          qPochhammer (PadicHua.a p s) (q p) (N - x))) else 0

omit [Fact p.Prime] in
/-- Exact reflection from the source nonpositive initial count to the actual positive count. -/
theorem finiteJointSourcePiWeight_reflection (s : ℝ) (N a : ℕ) (ha : a ≤ N) :
    finiteJointSourcePiWeight p s N (N - a) = finitePositiveInitialWeight p s N a := by
  rw [finiteJointSourcePiWeight, ite_eq_left (Nat.sub_le N a), Nat.sub_sub_self ha,
    finitePositiveInitialWeight, ite_eq_left ha]
  ring

/-- Theorem 3.5's literal initial count and first transition give the coupled initial law. -/
theorem finiteJointColumnInitialWeight_source35_literal {s : ℝ} (hs : -1 < s)
    (N a b : ℕ) (hab : a + b ≤ N) :
    finiteJointColumnInitialWeight p s N a b =
      finiteJointSourcePiWeight p s N (N - a) * transitionWeight p 0 (N - a) b := by
  rw [finiteJointSourcePiWeight_reflection p s N a (by omega)]
  exact finiteJointColumnInitialWeight_source35 p hs N a b hab

/-- The actual two initial column counts have precisely the coupled initial law. -/
theorem finiteHua_jointColumn_initial {s : ℝ} (hs : -1 < s) (N a b : ℕ) :
    finiteHua p s N {Z | spectrumTailCount (singularNumbers p N Z) 0 = a ∧
      spectrumNegativeColumnCount (singularNumbers p N Z) 0 = b} =
      ENNReal.ofReal (finiteJointColumnInitialWeight p s N a b) := by
  have hset : {Z : FinMat p N |
      (∀ i : Fin (0 + 1), spectrumTailCount (singularNumbers p N Z) (i.val : ℤ) = a) ∧
      (∀ i : Fin (0 + 1), spectrumNegativeColumnCount (singularNumbers p N Z) i.val = b)} =
      {Z | spectrumTailCount (singularNumbers p N Z) 0 = a ∧
        spectrumNegativeColumnCount (singularNumbers p N Z) 0 = b} := by
    ext Z
    constructor
    · intro h
      exact ⟨h.1 0, h.2 0⟩
    · intro h
      constructor
      · intro i
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
        subst i
        exact h.1
      · intro i
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
        subst i
        exact h.2
  have h := finiteHua_jointColumn_cylinder p hs N 0 0 (fun _ => a) (fun _ => b)
  rw [hset] at h
  simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h

/-- The source Theorem 3.4 initial nonnegative count is literally N minus the negative count. -/
theorem jointColumn_source34_initial_count {N : ℕ} (k : DeltaN N) :
    spectrumNonnegativeCount k = N - spectrumNegativeColumnCount k 0 := by
  have hle : spectrumNonnegativeCount k ≤ N := by
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  rw [spectrumNegativeColumnCount_zero, Nat.sub_sub_self hle]

/-- The source Theorem 3.5 nonpositive count is literally N minus the positive count. -/
theorem jointColumn_source35_initial_count {N : ℕ} (k : DeltaN N) :
    (Finset.univ.filter (fun j : Fin N => k.val j ≤ 0)).card = N - spectrumTailCount k 0 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (fun j => (0 : Exponent) < k.val j)
  have heq : (Finset.univ.filter (fun j : Fin N => ¬(0 : Exponent) < k.val j)).card =
      (Finset.univ.filter (fun j : Fin N => k.val j ≤ 0)).card := by simp only [not_lt]
  rw [heq, Finset.card_univ, Fintype.card_fin] at h
  have htail : (Finset.univ.filter (fun j : Fin N => (0 : Exponent) < k.val j)).card =
      spectrumTailCount k 0 := by rfl
  rw [htail] at h
  omega

theorem finiteJointColumnInitialWeight_nonneg {s : ℝ} (hs : -1 < s) (N a b : ℕ) :
    0 ≤ finiteJointColumnInitialWeight p s N a b := by
  rw [finiteJointColumnInitialWeight_core]
  exact mul_nonneg (mul_nonneg (jointColumnPrefactor_nonneg p hs N a b)
    (jointColumnCoreInitial_nonneg p hs a))
    (jointColumnCoreInitial_nonneg p (by norm_num : (-1 : ℝ) < 0) b)

/-- The coupled initial measure uses the literal displayed weights, with no normalization step. -/
def finiteJointColumnInitialMeasure (s : ℝ) (N : ℕ) : Measure (ℕ × ℕ) :=
  Measure.sum (fun z => ENNReal.ofReal (finiteJointColumnInitialWeight p s N z.1 z.2) • Measure.dirac z)

omit [Fact p.Prime] in
@[simp] theorem finiteJointColumnInitialMeasure_singleton (s : ℝ) (N : ℕ) (z : ℕ × ℕ) :
    finiteJointColumnInitialMeasure p s N {z} =
      ENNReal.ofReal (finiteJointColumnInitialWeight p s N z.1 z.2) := by
  simp [finiteJointColumnInitialMeasure, Measure.sum_apply, Measure.smul_apply, Pi.single_apply]

/-- The actual pair of initial counts has exactly the literal coupled initial measure. -/
theorem finiteHua_map_jointColumn_initial {s : ℝ} (hs : -1 < s) (N : ℕ) :
    (finiteHua p s N).map (fun Z =>
      (spectrumTailCount (singularNumbers p N Z) 0,
        spectrumNegativeColumnCount (singularNumbers p N Z) 0)) =
      finiteJointColumnInitialMeasure p s N := by
  apply Measure.ext_of_singleton
  intro z
  rcases z with ⟨a, b⟩
  have hm : Measurable (fun Z : FinMat p N =>
      (spectrumTailCount (singularNumbers p N Z) 0,
        spectrumNegativeColumnCount (singularNumbers p N Z) 0)) :=
    (measurable_of_countable (fun k : DeltaN N =>
      (spectrumTailCount k 0, spectrumNegativeColumnCount k 0))).comp (measurable_singularNumbers p N)
  rw [Measure.map_apply hm (measurableSet_singleton _), finiteJointColumnInitialMeasure_singleton]
  change finiteHua p s N {Z |
    (spectrumTailCount (singularNumbers p N Z) 0,
      spectrumNegativeColumnCount (singularNumbers p N Z) 0) = (a, b)} = _
  simpa only [Prod.mk.injEq] using finiteHua_jointColumn_initial p hs N a b

instance finiteJointColumnInitialMeasure_isProbabilityMeasure (s : ℝ) [hs : Fact (-1 < s)] (N : ℕ) :
    IsProbabilityMeasure (finiteJointColumnInitialMeasure p s N) := by
  rw [← finiteHua_map_jointColumn_initial p hs.out N]
  infer_instance

/-- The literal coupled weights have total mass one. -/
theorem finiteJointColumnInitialWeight_tsum_ofReal {s : ℝ} (hs : -1 < s) (N : ℕ) :
    (∑' z : ℕ × ℕ, ENNReal.ofReal (finiteJointColumnInitialWeight p s N z.1 z.2)) = 1 := by
  let : Fact (-1 < s) := ⟨hs⟩
  have h := measure_univ (μ := finiteJointColumnInitialMeasure p s N)
  simpa only [finiteJointColumnInitialMeasure, Measure.sum_apply _ MeasurableSet.univ,
    Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one] using h

end PadicHua
