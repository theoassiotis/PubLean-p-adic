module

public import LeanPadic.Infinite.OrbitalIidComparison
public import LeanPadic.Infinite.ThresholdSpectrum
public import LeanPadic.Haar.ScalarScaling

/-! A genuine scalar lower tail bound for finite independent-entry spectral
models, and its uniform transfer to actual finite orbital laws. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The exact Haar chance of an integral scalar being a unit. -/
theorem integerHaar_isUnit_scalar :
    integerHaar p {x : ℤ_[p] | IsUnit x} = 1 - (p : ℝ≥0∞)⁻¹ := by
  have heq : {x : ℤ_[p] | IsUnit x} = {x : ℤ_[p] | ‖x‖ < 1}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, PadicInt.isUnit_iff, not_lt]
    exact ⟨fun h => h.ge, fun h => le_antisymm (PadicInt.norm_le_one x) h⟩
  rw [heq, measure_compl (by measurability) (measure_ne_top _ _), measure_univ,
    integerHaar_open_unitBall]

/-- Evaluation of an independent Haar rectangle has the original scalar Haar law. -/
theorem rankOneRectangleHaar_map_scalar {m n : ℕ} (i : Fin m) (j : Fin n) :
    (rankOneRectangleHaar p m n).map (fun X => X i j) = integerHaar p := by
  have h := ((measurePreserving_eval (fun _ : Fin n => integerHaar p) j).comp
    (measurePreserving_eval (fun _ : Fin m => Measure.pi (fun _ : Fin n => integerHaar p)) i)).map_eq
  exact h

/-- The probability that one prescribed rectangle entry is a unit. -/
theorem rankOneRectangleHaar_scalar_isUnit {m n : ℕ} (i : Fin m) (j : Fin n) :
    rankOneRectangleHaar p m n {X | IsUnit (X i j)} = 1 - (p : ℝ≥0∞)⁻¹ := by
  have h := congrArg (fun μ : Measure ℤ_[p] => μ {x | IsUnit x})
    (rankOneRectangleHaar_map_scalar p i j)
  rw [Measure.map_apply (by fun_prop) Units.isOpen.measurableSet, integerHaar_isUnit_scalar] at h
  exact h

/-- Normalize every finite coefficient by the top exponent K. -/
def scalarNormalizedCoefficient (K : ℤ) (e : Exponent) (he : e ≤ (K : Exponent)) : ℤ_[p] :=
  ⟨(p : ℚ_[p]) ^ K * diagEntry p e, norm_scaled_diagEntry_le_one_of_le p K e he⟩

@[simp] theorem scalarNormalizedCoefficient_top (K : ℤ) :
    scalarNormalizedCoefficient p K (K : Exponent) le_rfl = 1 := by
  apply PadicInt.ext
  change (p : ℚ_[p]) ^ K * (p : ℚ_[p]) ^ (-K) = 1
  rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero K (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]

/-- If the first Y entry is a unit, the normalized scalar rank-one polynomial is exactly Haar. -/
theorem scalarNormalized_conditional_haar {N : ℕ} (i0 : Fin N) (c : Fin N → ℤ_[p])
    (hc : c i0 = 1) (Y : Fin N → Fin 1 → ℤ_[p]) (hY : IsUnit (Y i0 0)) :
    (rankOneRectangleHaar p 1 N).map
      (rankOneRectangleMap p (fun t j => c t * Y t j)) = rankOneRectangleHaar p 1 1 := by
  apply rankOneRectangleMap_haar_of_unit_minor p _ (fun _ => i0)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
  simpa only [Matrix.of_apply, hc, one_mul] using hY

/-- Every finite independent-entry model whose largest exponent exceeds M has scalar tail
probability at least the square of the scalar unit probability. -/
theorem finiteIidSpectrumCornerLaw_scalar_tail_lower {N : ℕ} (k : DeltaN N) (M : ℤ)
    (htop : ∃ j : Fin N, (M : Exponent) < k.val j) :
    (1 - (p : ℝ≥0∞)⁻¹) ^ 2 ≤
      finiteIidSpectrumCornerLaw p k 1 {Z | (p : ℝ) ^ M < ‖Z 0 0‖} := by
  obtain ⟨jtop, hjtop⟩ := htop
  have hN : 0 < N := Nat.zero_lt_of_lt jtop.isLt
  let i0 : Fin N := ⟨0, hN⟩
  have htop0 : (M : Exponent) < k.val i0 :=
    hjtop.trans_le (k.property (show i0 ≤ jtop from Nat.zero_le _))
  obtain ⟨K, hK⟩ : ∃ K : ℤ, k.val i0 = (K : Exponent) := by
    cases he : k.val i0 using WithBot.recBotCoe with
    | bot => simp only [he, WithBot.not_lt_bot] at htop0
    | coe K => exact ⟨K, rfl⟩
  have hMK : M < K := WithBot.coe_lt_coe.mp (hK ▸ htop0)
  let c : Fin N → ℤ_[p] := fun t => scalarNormalizedCoefficient p K (k.val t)
    ((k.property (show i0 ≤ t from Nat.zero_le _)).trans_eq hK)
  have hc : c i0 = 1 := by simp only [c, hK, scalarNormalizedCoefficient_top]
  let μX := rankOneRectangleHaar p 1 N
  let μY := rankOneRectangleHaar p N 1
  let A : Set (FinMat p 1) := {Z | (p : ℝ) ^ M < ‖Z 0 0‖}
  have hA : MeasurableSet A := by measurability
  let good : Set (Fin N → Fin 1 → ℤ_[p]) := {Y | IsUnit (Y i0 0)}
  have hgood : MeasurableSet good := Units.isOpen.measurableSet.preimage (by fun_prop)
  let u : ℝ≥0∞ := 1 - (p : ℝ≥0∞)⁻¹
  have hgoodmass : μY good = u := rankOneRectangleHaar_scalar_isUnit p i0 0
  have hsection (Y : Fin N → Fin 1 → ℤ_[p]) (hY : Y ∈ good) :
      u ≤ μX {X | (p : ℝ) ^ M < ‖weightedFrameCorner p k 1 (X, Y) 0 0‖} := by
    let f := rankOneRectangleMap p (m := 1) (fun t j => c t * Y t j)
    have hlaw := scalarNormalized_conditional_haar p i0 c hc Y hY
    have hunitmass : μX {X | IsUnit (f X 0 0)} = u := by
      have hh := congrArg (fun μ : Measure (Fin 1 → Fin 1 → ℤ_[p]) => μ {Z | IsUnit (Z 0 0)}) hlaw
      have hU : MeasurableSet {Z : Fin 1 → Fin 1 → ℤ_[p] | IsUnit (Z 0 0)} :=
        Units.isOpen.measurableSet.preimage (by fun_prop : Measurable (fun Z : Fin 1 → Fin 1 → ℤ_[p] => Z 0 0))
      rw [Measure.map_apply (continuous_rankOneRectangleMap p _).measurable hU,
        rankOneRectangleHaar_scalar_isUnit] at hh
      exact hh
    rw [← hunitmass]
    apply measure_mono
    intro X hX
    have hscale : (p : ℚ_[p]) ^ K * weightedFrameCorner p k 1 (X, Y) 0 0 =
        (f X 0 0 : ℚ_[p]) := by
      change (p : ℚ_[p]) ^ K * (∑ t : Fin N,
        diagEntry p (k.val t) * (X 0 t : ℚ_[p]) * (Y t 0 : ℚ_[p])) =
        ((∑ t : Fin N, X 0 t * (c t * Y t 0) : ℤ_[p]) : ℚ_[p])
      rw [Finset.mul_sum, PadicInt.coe_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [PadicInt.coe_mul (X 0 t) (c t * Y t 0), PadicInt.coe_mul (c t) (Y t 0)]
      change (p : ℚ_[p]) ^ K * (diagEntry p (k.val t) * (X 0 t : ℚ_[p]) * (Y t 0 : ℚ_[p])) =
        (X 0 t : ℚ_[p]) * (((p : ℚ_[p]) ^ K * diagEntry p (k.val t)) * (Y t 0 : ℚ_[p]))
      ring
    have hnorm : ‖weightedFrameCorner p k 1 (X, Y) 0 0‖ = (p : ℝ) ^ K := by
      have hh := congrArg norm hscale
      rw [norm_mul, Padic.norm_p_zpow, PadicInt.norm_coe, PadicInt.isUnit_iff.mp hX,
        zpow_neg] at hh
      have hpK : (p : ℝ) ^ K ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      exact mul_left_cancel₀ (inv_ne_zero hpK) (hh.trans (inv_mul_cancel₀ hpK).symm)
    change (p : ℝ) ^ M < ‖weightedFrameCorner p k 1 (X, Y) 0 0‖
    rw [hnorm]
    exact zpow_lt_zpow_right₀ (prime_real_one_lt p) hMK
  rw [finiteIidSpectrumCornerLaw_eq_product_map,
    Measure.map_apply (measurable_weightedFrameCorner p k 1) hA,
    Measure.prod_apply_symm (hA.preimage (measurable_weightedFrameCorner p k 1))]
  change u ^ 2 ≤ ∫⁻ Y, μX {X | (p : ℝ) ^ M < ‖weightedFrameCorner p k 1 (X, Y) 0 0‖} ∂μY
  calc
    _ = ∫⁻ Y, good.indicator (fun _ => u) Y ∂μY := by
      rw [lintegral_indicator_const hgood, hgoodmass, pow_two]
    _ ≤ _ := by
      apply lintegral_mono
      intro Y
      by_cases hY : Y ∈ good
      · simpa only [Set.indicator_of_mem hY] using hsection Y hY
      · simp only [Set.indicator_of_notMem hY, zero_le]

/-- Half the squared scalar unit probability is a uniform positive actual-orbital tail bound. -/
theorem exists_uniform_scalar_orbital_tail_lower_bound_explicit :
    ∃ N0 : ℕ, ∀ (N : ℕ), N0 ≤ N →
      ∀ (k : DeltaN N) (M : ℤ), (∃ j : Fin N, (M : Exponent) < k.val j) →
        (1 - (p : ℝ≥0∞)⁻¹) ^ 2 / 2 ≤
          projectedFiniteOrbitalMeasure p 1 k {Z | (p : ℝ) ^ M < ‖Z 0 0‖} := by
  let d : ℝ≥0∞ := (1 - (p : ℝ≥0∞)⁻¹) ^ 2
  have hinv : (p : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by
    exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hd : 0 < d := pos_iff_ne_zero.mpr (pow_ne_zero 2 (tsub_pos_iff_lt.mpr hinv).ne')
  have heighth : 0 < d / 8 := ENNReal.div_pos hd.ne' (by norm_num)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    (projectedFiniteOrbitalMeasure_iid_uniform_event_limit p 1 heighth)
  refine ⟨N0, fun N hN k M htop => ?_⟩
  have hA : MeasurableSet {Z : FinMat p 1 | (p : ℝ) ^ M < ‖Z 0 0‖} := by measurability
  have hcomparison := (hN0 N hN k _ hA).2.trans
    (add_le_add le_rfl (ENNReal.div_le_div_left (by norm_num : (2 : ℝ≥0∞) ≤ 8) d))
  have hlower := finiteIidSpectrumCornerLaw_scalar_tail_lower p k M htop
  have hh : d / 2 + d / 2 ≤
      projectedFiniteOrbitalMeasure p 1 k {Z | (p : ℝ) ^ M < ‖Z 0 0‖} + d / 2 := by
    rw [ENNReal.add_halves]
    exact hlower.trans hcomparison
  exact ENNReal.le_of_add_le_add_right (by dsimp [d]; finiteness) hh

/-- A dimension-independent positive lower bound for all finite orbital scalar tails. -/
theorem exists_uniform_scalar_orbital_tail_lower_bound :
    ∃ (N0 : ℕ) (δ : ℝ≥0∞), 0 < δ ∧ ∀ (N : ℕ), N0 ≤ N →
      ∀ (k : DeltaN N) (M : ℤ), (∃ j : Fin N, (M : Exponent) < k.val j) →
        δ ≤ projectedFiniteOrbitalMeasure p 1 k {Z | (p : ℝ) ^ M < ‖Z 0 0‖} := by
  obtain ⟨N0, hN0⟩ := exists_uniform_scalar_orbital_tail_lower_bound_explicit p
  have hinv : (p : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by
    exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hd : (1 - (p : ℝ≥0∞)⁻¹) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (tsub_pos_iff_lt.mpr hinv).ne'
  exact ⟨N0, _, ENNReal.half_pos hd, hN0⟩

end PadicHua
