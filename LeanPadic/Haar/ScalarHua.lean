module

public import LeanPadic.Haar.ScalarScaling
public import LeanPadic.Haar.FullRank
public import LeanPadic.Singular.HuaStrata
public import LeanPadic.Singular.ScalarOrbit

/-! Scalar shell volumes and the dimension-one finite Hua law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal BigOperators NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Evaluation identifies the one-by-one additive matrix ensemble with scalar Haar. -/
theorem matrixHaar_one_map_entry :
    (matrixHaar p 1).map (fun Z => Z 0 0) = scalarHaar p := by
  have h := (measurePreserving_funUnique (scalarHaar p) (Fin 1)).comp
    (measurePreserving_funUnique (Measure.pi (fun _ : Fin 1 => scalarHaar p)) (Fin 1))
  exact h.map_eq

/-- Additive volume of the scalar unit sphere. -/
theorem scalarHaar_norm_eq_one : scalarHaar p {x | ‖x‖ = 1} = 1 - (p : ℝ≥0∞)⁻¹ := by
  have hs : {x : ℚ_[p] | ‖x‖ = 1} = {x | ‖x‖ ≤ 1} \ {x | ‖x‖ < 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    exact ⟨fun h => ⟨h.le, by rw [h]; exact lt_irrefl 1⟩, fun h => le_antisymm h.1 (le_of_not_gt h.2)⟩
  rw [hs]
  calc
    _ = scalarHaar p {x : ℚ_[p] | ‖x‖ ≤ 1} - scalarHaar p {x : ℚ_[p] | ‖x‖ < 1} :=
      measure_sdiff (s₁ := {x : ℚ_[p] | ‖x‖ ≤ 1}) (s₂ := {x : ℚ_[p] | ‖x‖ < 1})
        (fun x hx => (show ‖x‖ < 1 from hx).le) (by measurability) (by
          rw [scalarHaar_open_unitBall]
          apply ENNReal.inv_ne_top.mpr
          exact_mod_cast (Fact.out : p.Prime).ne_zero)
    _ = _ := by rw [scalarHaar_norm_le_one, scalarHaar_open_unitBall]

/-- Every nonzero scalar sphere has its norm times the unit-sphere volume. -/
theorem scalarHaar_norm_eq_norm (a : ℚ_[p]) (ha : a ≠ 0) :
    scalarHaar p {x | ‖x‖ = ‖a‖} = (‖a‖₊ : ℝ≥0∞) * (1 - (p : ℝ≥0∞)⁻¹) := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have h := congrArg (fun μ : Measure ℚ_[p] => μ {x | ‖x‖ = 1})
    (scalarHaar_map_mul p a⁻¹ (inv_ne_zero ha))
  rw [Measure.map_apply (by fun_prop) (by measurability), Measure.smul_apply,
    nnnorm_inv, inv_inv, ENNReal.smul_def, smul_eq_mul, scalarHaar_norm_eq_one] at h
  have hpre : (fun x : ℚ_[p] => a⁻¹ * x) ⁻¹' {x | ‖x‖ = 1} = {x | ‖x‖ = ‖a‖} := by
    ext x
    change ‖a⁻¹ * x‖ = 1 ↔ ‖x‖ = ‖a‖
    rw [norm_mul, norm_inv]
    constructor
    · intro hx
      calc
        ‖x‖ = ‖a‖ * (‖a‖⁻¹ * ‖x‖) := by rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
        _ = ‖a‖ := by rw [hx, mul_one]
    · intro hx
      rw [hx, inv_mul_cancel₀ hn]
  rwa [hpre] at h

/-- Additive volume of the sphere corresponding to an integer singular exponent. -/
theorem scalarHaar_norm_eq_prime_zpow (k : ℤ) :
    scalarHaar p {x | ‖x‖ = (p : ℝ) ^ k} =
      ENNReal.ofReal ((1 - q p) * (p : ℝ) ^ k) := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := scalarHaar_norm_eq_norm p (diagEntry p (k : Exponent)) (zpow_ne_zero _ hp)
  rw [norm_diagEntry_coe] at h
  rw [h, ENNReal.ofReal_mul (sub_nonneg.mpr (q_lt_one p).le),
    ENNReal.ofReal_sub 1 (q_pos p).le, ENNReal.ofReal_one,
    show ENNReal.ofReal (q p) = (p : ℝ≥0∞)⁻¹ by
      rw [q, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos), ENNReal.ofReal_natCast]]
  have hn : ENNReal.ofReal ((p : ℝ) ^ k) = (‖diagEntry p (k : Exponent)‖₊ : ℝ≥0∞) := by
    rw [← norm_diagEntry_coe]
    simpa only [coe_nnnorm] using (ENNReal.ofReal_coe_nnreal (p := ‖diagEntry p (k : Exponent)‖₊))
  rw [hn, mul_comm]

/-- In dimension one, the singular stratum is exactly a scalar norm sphere. -/
theorem singularWitness_one_iff_norm (Z : FinMat p 1) (k : DeltaN 1) :
    singularWitness p Z k ↔ ‖Z 0 0‖ = ‖diagEntry p (k.val 0)‖ := by
  constructor
  · exact norm_eq_diagEntry_of_singularWitness_one p Z k
  · intro h
    have hk : singularNumbers p 1 Z = k := by
      apply Subtype.ext
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      apply diagEntry_norm_injective p
      exact (norm_eq_diagEntry_of_singularWitness_one p Z _ (singularNumbers_spec p 1 Z)).symm.trans h
    rw [← hk]
    exact singularNumbers_spec p 1 Z

/-- Additive volume of a dimension-one integer singular stratum. -/
theorem matrixHaar_one_singular_stratum (k : IntegerSpectrum 1) :
    matrixHaar p 1 {Z | singularWitness p Z (integerSpectrumParameter k)} =
      ENNReal.ofReal ((1 - q p) * (p : ℝ) ^ (k.val 0)) := by
  have hset : {Z : FinMat p 1 | singularWitness p Z (integerSpectrumParameter k)} =
      (fun Z => Z 0 0) ⁻¹' {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ (k.val 0)} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, singularWitness_one_iff_norm,
      integerSpectrumParameter, norm_diagEntry_coe]
  rw [hset]
  calc
    _ = (matrixHaar p 1).map (fun Z : FinMat p 1 => Z 0 0)
        {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ (k.val 0)} :=
      (Measure.map_apply (by fun_prop) (by measurability)).symm
    _ = _ := by rw [matrixHaar_one_map_entry, scalarHaar_norm_eq_prime_zpow]

/-- Proposition 3.1's source weight simplified in dimension one. -/
theorem finiteSingularWeight_one (s : ℝ) (k : IntegerSpectrum 1) :
    finiteSingularWeight p s 1 k = huaConstant p s 1 * (1 - q p) *
      (p : ℝ) ^ (-(s + 2) * max (k.val 0 : ℝ) 0 + (k.val 0 : ℝ)) := by
  have hq : 1 - q p ≠ 0 := (sub_pos.mpr (q_lt_one p)).ne'
  have hm : finiteMultiplicity k (k.val 0) = 1 := by
    unfold finiteMultiplicity
    have hf : Finset.univ.filter (fun j : Fin 1 => k.val j = k.val 0) = Finset.univ := by
      apply Finset.filter_eq_self.mpr
      intro j hj
      rw [Subsingleton.elim j 0]
    rw [hf]
    simp
  have himg : Finset.univ.image k.val = {k.val 0} := by
    simp [Finset.univ_unique]
  have hpoch : qPochhammer (q p) (q p) 1 = 1 - q p := by simp [qPochhammer]
  unfold finiteSingularWeight
  rw [himg, Finset.prod_singleton, hm, hpoch]
  simp only [Fintype.sum_unique, Fin.default_eq_zero, Fin.val_zero]
  norm_num
  field_simp [hq]

/-- The exact dimension-one instance of Proposition 3.1. -/
theorem finiteSingularLaw31_one {s : ℝ} (hs : -1 < s) (k : IntegerSpectrum 1) :
    finiteHua p s 1 {Z | singularWitness p Z (integerSpectrumParameter k)} =
      ENNReal.ofReal (finiteSingularWeight p s 1 k) := by
  let D : FinMat p 1 := Matrix.diagonal (fun j => diagEntry p ((integerSpectrumParameter k).val j))
  have hw : singularWitness p D (integerSpectrumParameter k) := by
    refine ⟨1, 1, ?_⟩
    simp [D, rationalMatrix_one]
  have hg := gamma_integerSpectrum p D k hw
  simp only [Fintype.sum_unique, Fin.default_eq_zero] at hg
  rw [finiteHua_singularStratum, matrixHaar_one_singular_stratum]
  unfold huaDensity
  dsimp [D] at hg
  rw [hg, finiteSingularWeight_one]
  rw [← ENNReal.ofReal_mul (mul_nonneg (huaConstant_pos p hs 1).le (Real.rpow_nonneg (by positivity) _))]
  congr 1
  simp only [Nat.cast_one]
  have hp : 0 < (p : ℝ) := lt_trans zero_lt_one (prime_real_one_lt p)
  rw [← Real.rpow_mul hp.le, ← Real.rpow_intCast]
  have hexp : max (k.val 0 : ℝ) 0 * (-s - 2 * 1) + (k.val 0 : ℝ) =
      -(s + 2) * max (k.val 0 : ℝ) 0 + (k.val 0 : ℝ) := by ring
  rw [show huaConstant p s 1 * (p : ℝ) ^ (max (k.val 0 : ℝ) 0 * (-s - 2 * 1)) *
      ((1 - q p) * (p : ℝ) ^ (k.val 0 : ℝ)) =
      huaConstant p s 1 * (1 - q p) *
        ((p : ℝ) ^ (max (k.val 0 : ℝ) 0 * (-s - 2 * 1)) * (p : ℝ) ^ (k.val 0 : ℝ)) by ring,
    ← Real.rpow_add hp, hexp]

/-- Positive scalar exponents give the geometric tail with ratio a=p^(-1-s). -/
theorem finiteSingularWeight_one_nat (s : ℝ) (n : ℕ) :
    finiteSingularWeight p s 1 (constantIntegerSpectrum 1 (n : ℤ)) =
      huaConstant p s 1 * (1 - q p) * a p s ^ n := by
  rw [finiteSingularWeight_one]
  simp only [constantIntegerSpectrum, Int.cast_natCast, max_eq_left (Nat.cast_nonneg n)]
  congr 1
  rw [a, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (lt_trans zero_lt_one (prime_real_one_lt p)))]
  congr 1
  ring

/-- Negative scalar exponents give the geometric tail with ratio q=1/p. -/
theorem finiteSingularWeight_one_neg (s : ℝ) (n : ℕ) :
    finiteSingularWeight p s 1 (constantIntegerSpectrum 1 (-((n : ℤ) + 1))) =
      huaConstant p s 1 * (1 - q p) * q p ^ (n + 1) := by
  rw [finiteSingularWeight_one]
  simp only [constantIntegerSpectrum, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
  rw [max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n : ℝ) + 1) ≤ 0)]
  simp only [mul_zero, zero_add]
  congr 1
  rw [q, inv_pow, ← zpow_natCast]
  have he : -((n : ℝ) + 1) = ((-((n : ℤ) + 1) : ℤ) : ℝ) := by norm_cast
  rw [he, Real.rpow_intCast, zpow_neg, Int.natCast_add, Int.natCast_one]

omit [Fact p.Prime] in
/-- The dimension-one normalizing constant is an elementary rational factor. -/
theorem huaConstant_one (s : ℝ) :
    huaConstant p s 1 = (1 - a p s) / (1 - a p s * q p) := by
  unfold huaConstant
  simp [qPochhammer, Finset.prod_range_succ]
  field_simp

/-- The scalar Proposition 3.1 weights genuinely sum to one. -/
theorem hasSum_finiteSingularWeight_one {s : ℝ} (hs : -1 < s) :
    HasSum (fun k : ℤ => finiteSingularWeight p s 1 (constantIntegerSpectrum 1 k)) 1 := by
  let C := huaConstant p s 1 * (1 - q p)
  have hpos : HasSum (fun n : ℕ => finiteSingularWeight p s 1 (constantIntegerSpectrum 1 (n : ℤ)))
      (C * (1 - a p s)⁻¹) := by
    simpa only [finiteSingularWeight_one_nat] using
      HasSum.mul_left C (hasSum_geometric_of_lt_one (a_pos p s).le (a_lt_one p hs))
  have hneg : HasSum (fun n : ℕ => finiteSingularWeight p s 1 (constantIntegerSpectrum 1 (-((n : ℤ) + 1))))
      ((C * q p) * (1 - q p)⁻¹) := by
    have h := HasSum.mul_left (C * q p) (hasSum_geometric_of_lt_one (q_pos p).le (q_lt_one p))
    simpa only [finiteSingularWeight_one_neg, pow_succ, C, mul_assoc, mul_left_comm, mul_comm] using h
  have h := HasSum.of_nat_of_neg_add_one
    (f := fun k : ℤ => finiteSingularWeight p s 1 (constantIntegerSpectrum 1 k)) hpos hneg
  have ha : 1 - a p s ≠ 0 := (sub_pos.mpr (a_lt_one p hs)).ne'
  have hq : 1 - q p ≠ 0 := (sub_pos.mpr (q_lt_one p)).ne'
  have haq : 1 - a p s * q p ≠ 0 := by
    have hlt : a p s * q p < 1 :=
      (mul_le_of_le_one_right (a_pos p s).le (q_lt_one p).le).trans_lt (a_lt_one p hs)
    exact (sub_pos.mpr hlt).ne'
  convert h using 1
  dsimp [C]
  rw [huaConstant_one]
  field_simp [ha, hq, haq]
  ring

/-- The ENNReal masses of all integer scalar strata sum to one. -/
theorem tsum_finiteSingularWeight_one {s : ℝ} (hs : -1 < s) :
    (∑' k : ℤ, ENNReal.ofReal (finiteSingularWeight p s 1 (constantIntegerSpectrum 1 k))) = 1 := by
  have hnonneg (k : ℤ) : 0 ≤ finiteSingularWeight p s 1 (constantIntegerSpectrum 1 k) := by
    rw [finiteSingularWeight_one]
    exact mul_nonneg (mul_nonneg (huaConstant_pos p hs 1).le (sub_pos.mpr (q_lt_one p)).le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg (hasSum_finiteSingularWeight_one p hs).summable,
    (hasSum_finiteSingularWeight_one p hs).tsum_eq, ENNReal.ofReal_one]

/-- The actual finite Hua measure is a probability in dimension one. -/
theorem finiteHuaProbability_one {s : ℝ} (hs : -1 < s) : IsProbabilityMeasure (finiteHua p s 1) := by
  let S : ℤ → Set (FinMat p 1) := fun k =>
    {Z | singularWitness p Z (integerSpectrumParameter (constantIntegerSpectrum 1 k))}
  have hmeas (k : ℤ) : MeasurableSet (S k) := singularStrataMeasurable p 1 _
  have hdisj : Pairwise (fun k l => Disjoint (S k) (S l)) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    intro Z hk hl
    have h := singularNumbers_unique p Z _ _ hk hl
    have h0 := congrArg (fun a : DeltaN 1 => a.val 0) h
    change (k : Exponent) = (l : Exponent) at h0
    exact hkl (WithBot.coe_inj.mp h0)
  have hcover : (⋃ k : ℤ, S k) = {Z : FinMat p 1 | Z.det ≠ 0} := by
    ext Z
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      apply (det_eq_zero_iff_bottom_of_singularWitness p Z _ hk).not.mpr
      simp [integerSpectrumParameter, constantIntegerSpectrum]
    · intro hZ
      change Z.det ≠ 0 at hZ
      apply Set.mem_iUnion.mpr
      refine ⟨-(Z 0 0).valuation, ?_⟩
      apply (singularWitness_one_iff_norm p Z _).mpr
      have hx : Z 0 0 ≠ 0 := by simpa only [Matrix.det_fin_one] using hZ
      simpa only [integerSpectrumParameter, constantIntegerSpectrum, norm_diagEntry_coe] using
        Padic.norm_eq_zpow_neg_valuation hx
  have huniv : (Set.univ : Set (FinMat p 1)) = {Z | Z.det = 0} ∪ ⋃ k : ℤ, S k := by
    rw [hcover]
    ext Z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
    exact em (Z.det = 0)
  have hzdisj : Disjoint {Z : FinMat p 1 | Z.det = 0} (⋃ k : ℤ, S k) := by
    rw [hcover]
    exact Set.disjoint_left.mpr (fun Z hz hn => hn hz)
  constructor
  rw [huniv, measure_union hzdisj (MeasurableSet.iUnion hmeas), finiteHua_det_zero,
    zero_add, measure_iUnion hdisj hmeas]
  have hmass (k : ℤ) : finiteHua p s 1 (S k) =
      ENNReal.ofReal (finiteSingularWeight p s 1 (constantIntegerSpectrum 1 k)) :=
    finiteSingularLaw31_one p hs _
  simp_rw [hmass]
  exact tsum_finiteSingularWeight_one p hs

end PadicHua
