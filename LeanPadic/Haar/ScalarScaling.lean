module

public import LeanPadic.Haar.Residue
public import LeanPadic.QSeries
public import LeanPadic.Singular.Scalar

/-! The p-adic scaling constant for the additive Haar measure. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal Classical

namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem norm_lt_one_iff_le_inv_prime (x : ℚ_[p]) :
    ‖x‖ < 1 ↔ ‖x‖ ≤ (p : ℝ)⁻¹ := by
  have hp := prime_real_one_lt p
  by_cases hx : x = 0
  · simp [hx, inv_nonneg.mpr (lt_trans zero_lt_one hp).le]
  · rw [Padic.norm_eq_zpow_neg_valuation hx, ← zpow_neg_one (p : ℝ),
      zpow_lt_one_iff_right₀ hp, zpow_le_zpow_iff_right₀ hp]
    omega

theorem integerHaar_open_unitBall :
    integerHaar p {x : ℤ_[p] | ‖x‖ < 1} = (p : ℝ≥0∞)⁻¹ := by
  have h := congrArg (fun μ : Measure (ZMod p) => μ {(0 : ZMod p)})
    (integerHaar_map_toZMod p)
  rw [Measure.map_apply (continuous_toZMod p).measurable (measurableSet_singleton _),
    residueHaar_singleton] at h
  have hs : (PadicInt.toZMod : ℤ_[p] → ZMod p) ⁻¹' {(0 : ZMod p)} =
      {x : ℤ_[p] | ‖x‖ < 1} := by
    ext x
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      map_zero, sub_zero] using (toZMod_eq_iff_norm_sub_lt_one p x 0)
  rwa [hs] at h

theorem scalarHaar_open_unitBall :
    scalarHaar p {x : ℚ_[p] | ‖x‖ < 1} = (p : ℝ≥0∞)⁻¹ := by
  have hs : MeasurableSet {x : ℚ_[p] | ‖x‖ < 1} := by measurability
  have h := congrArg (fun μ : Measure ℚ_[p] => μ {x | ‖x‖ < 1})
    (integerHaar_map_coe p)
  have hf : Measurable (fun x : ℤ_[p] => (x : ℚ_[p])) :=
    (show Topology.IsOpenEmbedding (fun x : ℤ_[p] => (x : ℚ_[p])) from
      PadicInt.isOpenEmbedding_coe).continuous.measurable
  rw [Measure.map_apply hf hs,
    Measure.restrict_apply hs] at h
  have hi : {x : ℚ_[p] | ‖x‖ < 1} ∩ {x | ‖x‖ ≤ 1} = {x | ‖x‖ < 1} :=
    Set.inter_eq_left.mpr (fun x hx => (show ‖x‖ < 1 from hx).le)
  rw [hi] at h
  rw [← h]
  simpa only [Set.preimage_ofPred_eq, PadicInt.norm_coe] using integerHaar_open_unitBall p

theorem scalarHaar_closed_primeBall :
    scalarHaar p {x : ℚ_[p] | ‖x‖ ≤ (p : ℝ)⁻¹} = (p : ℝ≥0∞)⁻¹ := by
  have hs : {x : ℚ_[p] | ‖x‖ ≤ (p : ℝ)⁻¹} = {x | ‖x‖ < 1} := by
    ext x
    exact (norm_lt_one_iff_le_inv_prime p x).symm
  rw [hs, scalarHaar_open_unitBall]

/-- Dividing a field variable by p scales its pushforward Haar measure by 1/p. -/
theorem scalarHaar_map_mul_inv_prime :
    (scalarHaar p).map (fun x : ℚ_[p] => (p : ℚ_[p])⁻¹ * x) =
      (p : ℝ≥0)⁻¹ • scalarHaar p := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let e : ℚ_[p] ≃+ ℚ_[p] :=
    { toFun := fun x => (p : ℚ_[p])⁻¹ * x
      invFun := fun x => (p : ℚ_[p]) * x
      left_inv := by intro x; simp [hp]
      right_inv := by intro x; simp [hp]
      map_add' := fun x y => mul_add _ x y }
  have he : Continuous e := continuous_const.mul continuous_id
  have he' : Continuous e.symm := continuous_const.mul continuous_id
  have : Measure.IsAddHaarMeasure (scalarHaar p) := by
    unfold scalarHaar
    infer_instance
  have : Measure.IsAddHaarMeasure ((scalarHaar p).map e) :=
    e.isAddHaarMeasure_map (scalarHaar p) he he'
  have hpre : e ⁻¹' {x : ℚ_[p] | ‖x‖ ≤ 1} =
      {x | ‖x‖ ≤ (p : ℝ)⁻¹} := by
    ext x
    change ‖(p : ℚ_[p])⁻¹ * x‖ ≤ 1 ↔ ‖x‖ ≤ (p : ℝ)⁻¹
    rw [norm_mul, norm_inv, Padic.norm_p, inv_inv]
    simpa only [mul_one] using
      (le_inv_mul_iff₀ (lt_trans zero_lt_one (prime_real_one_lt p))
        (a := ‖x‖) (b := 1)).symm
  have hs : MeasurableSet {x : ℚ_[p] | ‖x‖ ≤ 1} := by measurability
  have hm : (scalarHaar p).map e {x | ‖x‖ ≤ 1} = (p : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply he.measurable hs, hpre, scalarHaar_closed_primeBall]
  have h := Measure.isAddLeftInvariant_eq_smul ((scalarHaar p).map e) (scalarHaar p)
  have hc := congrArg (fun μ : Measure ℚ_[p] => μ {x | ‖x‖ ≤ 1}) h
  simp only [hm, Measure.smul_apply, scalarHaar_norm_le_one, ENNReal.smul_def,
    smul_eq_mul, mul_one] at hc
  have hf : Measure.addHaarScalarFactor ((scalarHaar p).map e) (scalarHaar p) =
      (p : ℝ≥0)⁻¹ := by
    apply ENNReal.coe_inj.mp
    have hpNN : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    simpa only [ENNReal.coe_inv hpNN, ENNReal.coe_natCast] using hc.symm
  rw [hf] at h
  exact h

/-- Composition of two checked scalar Haar dilation formulas. -/
theorem scalarHaar_map_mul_comp (a b : ℚ_[p]) (c d : ℝ≥0)
    (ha : (scalarHaar p).map (fun x => a * x) = c • scalarHaar p)
    (hb : (scalarHaar p).map (fun x => b * x) = d • scalarHaar p) :
    (scalarHaar p).map (fun x => (a * b) * x) = (c * d) • scalarHaar p := by
  have hfun : (fun x : ℚ_[p] => (a * b) * x) = (fun x => a * x) ∘ (fun x => b * x) := by
    funext x
    exact mul_assoc a b x
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), hb,
    Measure.map_smul _ (by fun_prop), ha, smul_smul, mul_comm]

/-- Inverting a checked nonzero scalar dilation inverts its scaling constant. -/
theorem scalarHaar_map_mul_inv (a : ℚ_[p]) (c : ℝ≥0) (ha0 : a ≠ 0) (hc0 : c ≠ 0)
    (ha : (scalarHaar p).map (fun x => a * x) = c • scalarHaar p) :
    (scalarHaar p).map (fun x => a⁻¹ * x) = c⁻¹ • scalarHaar p := by
  have h := congrArg (Measure.map (fun x : ℚ_[p] => a⁻¹ * x)) ha
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_smul _ (by fun_prop)] at h
  have hfun : (fun x : ℚ_[p] => a⁻¹ * x) ∘ (fun x => a * x) = id := by
    funext x
    simp [ha0]
  rw [hfun, Measure.map_id] at h
  have h' := congrArg (fun μ : Measure ℚ_[p] => c⁻¹ • μ) h
  simpa only [smul_smul, inv_mul_cancel₀ hc0, one_smul] using h'.symm

/-- Integer powers of dividing by p have the corresponding integer-power Haar factor. -/
theorem scalarHaar_map_mul_inv_prime_zpow (k : ℤ) :
    (scalarHaar p).map (fun x : ℚ_[p] => ((p : ℚ_[p])⁻¹) ^ k * x) =
      ((p : ℝ≥0)⁻¹) ^ k • scalarHaar p := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpNN : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_inv := scalarHaar_map_mul_inv p (p : ℚ_[p])⁻¹ (p : ℝ≥0)⁻¹
    (inv_ne_zero hp) (inv_ne_zero hpNN) (scalarHaar_map_mul_inv_prime p)
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one₀ (inv_ne_zero hp), zpow_add_one₀ (inv_ne_zero hpNN)]
    exact scalarHaar_map_mul_comp p _ _ _ _ ih (scalarHaar_map_mul_inv_prime p)
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by omega,
      zpow_add₀ (inv_ne_zero hp), zpow_add₀ (inv_ne_zero hpNN), zpow_neg_one, zpow_neg_one]
    exact scalarHaar_map_mul_comp p _ _ _ _ ih h_inv

/-- Multiplication by an integral unit preserves normalized scalar Haar. -/
theorem scalarHaar_map_mul_unit (u : ℤ_[p]ˣ) :
    (scalarHaar p).map (fun x : ℚ_[p] => (u : ℚ_[p]) * x) = scalarHaar p := by
  have hu : ‖(u : ℚ_[p])‖ = 1 := by rw [PadicInt.norm_coe, PadicInt.norm_units]
  have hu0 : (u : ℚ_[p]) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  let e : ℚ_[p] ≃+ ℚ_[p] :=
    { toFun := fun x => (u : ℚ_[p]) * x
      invFun := fun x => (u : ℚ_[p])⁻¹ * x
      left_inv := by intro x; simp [hu0]
      right_inv := by intro x; simp [hu0]
      map_add' := fun x y => mul_add _ x y }
  have he : Continuous e := continuous_const.mul continuous_id
  have he' : Continuous e.symm := continuous_const.mul continuous_id
  have : Measure.IsAddHaarMeasure (scalarHaar p) := by unfold scalarHaar; infer_instance
  have : Measure.IsAddHaarMeasure ((scalarHaar p).map e) :=
    e.isAddHaarMeasure_map (scalarHaar p) he he'
  have hm : (scalarHaar p).map e {x : ℚ_[p] | ‖x‖ ≤ 1} = 1 := by
    rw [Measure.map_apply he.measurable (by measurability)]
    change scalarHaar p {x | ‖(u : ℚ_[p]) * x‖ ≤ 1} = 1
    simpa only [norm_mul, hu, one_mul] using scalarHaar_norm_le_one p
  have h := Measure.isAddLeftInvariant_eq_smul ((scalarHaar p).map e) (scalarHaar p)
  have hc := congrArg (fun μ : Measure ℚ_[p] => μ {x | ‖x‖ ≤ 1}) h
  simp only [hm, Measure.smul_apply, scalarHaar_norm_le_one, ENNReal.smul_def,
    smul_eq_mul, mul_one] at hc
  have hf : Measure.addHaarScalarFactor ((scalarHaar p).map e) (scalarHaar p) = 1 :=
    ENNReal.coe_inj.mp hc.symm
  rw [hf, one_smul] at h
  exact h

/-- Multiplication by any nonzero field scalar scales additive Haar by the
inverse p-adic norm. -/
theorem scalarHaar_map_mul (a : ℚ_[p]) (ha : a ≠ 0) :
    (scalarHaar p).map (fun x => a * x) = ‖a‖₊⁻¹ • scalarHaar p := by
  obtain ⟨k, u, h⟩ := exists_unit_mul_diagEntry p a
  cases k using WithBot.recBotCoe with
  | bot => simp only [diagEntry_bot, mul_zero] at h; exact (ha h).elim
  | coe k =>
    have hu : ‖(u : ℚ_[p])‖₊ = 1 := by
      apply NNReal.coe_injective
      exact (PadicInt.norm_coe _).trans (PadicInt.norm_units u)
    rw [h, nnnorm_mul, hu, one_mul]
    have hn : ‖diagEntry p (k : Exponent)‖₊⁻¹ = ((p : ℝ≥0)⁻¹) ^ k := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_inv, coe_nnnorm, norm_diagEntry_coe, NNReal.coe_zpow, NNReal.coe_natCast,
        inv_zpow]
    rw [hn]
    have hk : diagEntry p (k : Exponent) = ((p : ℚ_[p])⁻¹) ^ k := by
      simp only [diagEntry, zpow_neg, inv_zpow]
    rw [hk]
    simpa only [one_mul] using scalarHaar_map_mul_comp p (u : ℚ_[p])
      (((p : ℚ_[p])⁻¹) ^ k) 1 (((p : ℝ≥0)⁻¹) ^ k)
      (by simpa only [one_smul] using scalarHaar_map_mul_unit p u)
      (scalarHaar_map_mul_inv_prime_zpow p k)

end PadicHua
