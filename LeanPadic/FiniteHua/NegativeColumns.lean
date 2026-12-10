module

public import LeanPadic.FiniteHua.NegativeLimit
public import LeanPadic.Partition.NegativePath

/-! The negative-column branch of Theorem 3.4, arXiv:2009.04762v2, pp.12–13.
The correction has the squared initial q-factorial and excludes zero
multiplicity from the negative path denominator. Here the initial count is the
number of strictly negative exponents and transitions are exactly `P^(0)`. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The literal initial law of the strictly negative count, reflected from the
source nonnegative-count law and zero beyond the finite dimension. -/
def finiteNegativeInitialWeight (s : ℝ) (N b : ℕ) : ℝ :=
  if b ≤ N then finiteTildeWeight p s N (N - b) else 0

omit [Fact p.Prime] in
theorem finiteNegativeInitialWeight_formula (s : ℝ) (N b : ℕ) :
    finiteNegativeInitialWeight p s N b = if b ≤ N then
      (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
        ((p : ℝ) ^ (-(b : ℝ) ^ 2) /
          (qPochhammer (q p) (q p) (N - b) * qPochhammer (a p s) (q p) (N - b) *
            qPochhammer (q p) (q p) b ^ 2)) else 0 := by
  unfold finiteNegativeInitialWeight
  split_ifs with hb
  · rw [finiteTildeWeight, ite_eq_left (Nat.sub_le N b), Nat.sub_sub_self hb]
  · rfl

/-- Finite negative-partition weights relative to the true `s=0` partition law. -/
def finiteNegativeReweight (s : ℝ) (N b : ℕ) : ℝ :=
  if b ≤ N then
    (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) /
      (qPochhammer (q p) (q p) (N - b) * qPochhammer (a p s) (q p) (N - b) *
        qPochhammerInf (q p) (q p))
  else 0

theorem finiteNegativeReweight_nonneg {s : ℝ} (hs : -1 < s) (N b : ℕ) :
    0 ≤ finiteNegativeReweight p s N b := by
  unfold finiteNegativeReweight
  split_ifs
  · exact div_nonneg (mul_nonneg (huaConstant_pos p hs N).le (sq_nonneg _))
      (mul_nonneg (mul_nonneg (q_pochhammer_pos p _).le (a_pochhammer_pos p hs _).le)
        (qPochhammerInf_pos (q_pos p).le (q_lt_one p) (q_pos p).le (q_lt_one p)).le)
  · rfl

theorem finiteNegativePartitionWeight_reweight (s : ℝ) (N : ℕ) (lam : Partition) :
    finiteNegativePartitionWeight p s N lam =
      finiteNegativeReweight p s N (partitionLength lam) * partitionWeight p 0 lam := by
  rw [partitionWeight_eq_core_mul, a_zero_eq_q]
  unfold finiteNegativePartitionWeight finiteNegativeReweight
  split_ifs
  · field_simp [ne_of_gt (qPochhammerInf_pos (q_pos p).le (q_lt_one p)
      (q_pos p).le (q_lt_one p))]
  · simp only [zero_mul]

theorem finiteNegativeReweight_initialWeight (s : ℝ) (N b : ℕ) :
    finiteNegativeReweight p s N b * initialWeight p 0 b =
      finiteNegativeInitialWeight p s N b := by
  rw [finiteNegativeInitialWeight_formula]
  unfold finiteNegativeReweight initialWeight
  simp only [a_zero_eq_q, zero_mul, sub_zero]
  split_ifs
  · field_simp [ne_of_gt (qPochhammerInf_pos (q_pos p).le (q_lt_one p)
      (q_pos p).le (q_lt_one p))]
  · simp only [zero_mul]

/-- The actual finite negative partition has the literal reflected initial law
and the unmodified `s=0` transition kernel on every finite history. -/
theorem finiteNegativePartitionWeight_cylinder {s : ℝ} (hs : -1 < s) (N n : ℕ)
    (x : Fin (n + 1) → ℕ) :
    (∑' lam : Partition, if (∀ i : Fin (n + 1), columnLength lam i.val = x i) then
      ENNReal.ofReal (finiteNegativePartitionWeight p s N lam) else 0) =
      ENNReal.ofReal (finiteNegativeInitialWeight p s N (x 0) *
        ∏ i : Fin n, transitionWeight p 0 (x i.castSucc) (x i.succ)) := by
  have hterm (lam : Partition) :
      (if (∀ i : Fin (n + 1), columnLength lam i.val = x i) then
        ENNReal.ofReal (finiteNegativePartitionWeight p s N lam) else 0) =
      ENNReal.ofReal (finiteNegativeReweight p s N (x 0)) *
        (if (∀ i : Fin (n + 1), columnLength lam i.val = x i) then
          ENNReal.ofReal (partitionWeight p 0 lam) else 0) := by
    by_cases hmem : ∀ i : Fin (n + 1), columnLength lam i.val = x i
    · have hL : partitionLength lam = x 0 := by
        simpa only [Fin.val_zero, columnLength_zero_eq_length] using hmem 0
      rw [ite_eq_left hmem, ite_eq_left hmem, finiteNegativePartitionWeight_reweight p,
        hL, ENNReal.ofReal_mul (finiteNegativeReweight_nonneg p hs N (x 0))]
    · simp only [hmem, reduceIte, mul_zero]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, partitionWeight_cylinder_tsum p (by norm_num : (-1 : ℝ) < 0) n x,
    ← ENNReal.ofReal_mul (finiteNegativeReweight_nonneg p hs N (x 0)),
    ← mul_assoc, finiteNegativeReweight_initialWeight]

/-- The negative histories of the actual finite spectral weights. -/
theorem finiteSingularWeight_negativeColumn_cylinder {s : ℝ} (hs : -1 < s) (N n : ℕ)
    (x : Fin (n + 1) → ℕ) :
    (∑' k : IntegerSpectrum N,
      if (∀ i : Fin (n + 1), integerNegativeColumnLength k i.val = x i) then
        ENNReal.ofReal (finiteSingularWeight p s N k) else 0) =
      ENNReal.ofReal (finiteNegativeInitialWeight p s N (x 0) *
        ∏ i : Fin n, transitionWeight p 0 (x i.castSucc) (x i.succ)) := by
  have h := finiteSingularWeight_negativePartition_tsum p hs N
    (fun lam => ∀ i : Fin (n + 1), columnLength lam i.val = x i)
  simp only [negativeSpectrumPartition_columnLength] at h
  rw [h]
  convert finiteNegativePartitionWeight_cylinder p hs N n x using 1
  apply tsum_congr
  intro lam
  split_ifs <;> rfl

/-- Actual extended negative columns. Bottom entries are included; their strata
have already been proved null for finite Hua, and no integer selector is used. -/
def spectrumNegativeColumnCount {N : ℕ} (k : DeltaN N) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => k.val j ≤ ((-(i + 1 : ℤ) : ℤ) : Exponent))).card

theorem spectrumNegativeColumnCount_integerSpectrumParameter {N : ℕ}
    (k : IntegerSpectrum N) (i : ℕ) :
    spectrumNegativeColumnCount (integerSpectrumParameter k) i = integerNegativeColumnLength k i := by
  unfold spectrumNegativeColumnCount integerNegativeColumnLength integerSpectrumParameter
  congr 1

/-- The negative initial count is literally the complement of the nonnegative count. -/
theorem spectrumNegativeColumnCount_zero {N : ℕ} (k : DeltaN N) :
    spectrumNegativeColumnCount k 0 = N - spectrumNonnegativeCount k := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (fun j => (0 : Exponent) ≤ k.val j)
  have heq : (Finset.univ.filter (fun j : Fin N => ¬(0 : Exponent) ≤ k.val j)).card =
      spectrumNegativeColumnCount k 0 := by
    unfold spectrumNegativeColumnCount
    congr 1
    apply Finset.filter_congr
    intro j hj
    cases k.val j using WithBot.recBotCoe with
    | bot =>
      simp only [← (WithBot.coe_zero (α := ℤ)), WithBot.not_coe_le_bot,
        not_false_eq_true, bot_le]
    | coe z =>
      simp only [← (WithBot.coe_zero (α := ℤ)), WithBot.coe_le_coe, Nat.cast_zero]
      omega
  rw [heq, Finset.card_univ, Fintype.card_fin] at h
  unfold spectrumNonnegativeCount
  omega

/-- Theorem 3.4's negative branch for the actual finite Hua measure, including
all finite cutoffs, empty histories, and impossible histories. -/
theorem finiteHua_negativeColumn_cylinder {s : ℝ} (hs : -1 < s) (N n : ℕ)
    (x : Fin (n + 1) → ℕ) :
    finiteHua p s N {Z | ∀ i : Fin (n + 1),
      spectrumNegativeColumnCount (singularNumbers p N Z) i.val = x i} =
      ENNReal.ofReal (finiteNegativeInitialWeight p s N (x 0) *
        ∏ i : Fin n, transitionWeight p 0 (x i.castSucc) (x i.succ)) := by
  change finiteHua p s N ((singularNumbers p N) ⁻¹'
    {k | ∀ i : Fin (n + 1), spectrumNegativeColumnCount k i.val = x i}) = _
  rw [finiteHua_singular_event_tsum p hs N]
  convert finiteSingularWeight_negativeColumn_cylinder p hs N n x using 1
  apply tsum_congr
  intro k
  simp only [Set.mem_ofPred_eq, spectrumNegativeColumnCount_integerSpectrumParameter]

end PadicHua
