module

public import LeanPadic.Infinite.ParameterContinuity
public import LeanPadic.Infinite.CornerWeakConvergence
public import LeanPadic.Infinite.RankOneAbsorption
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Algebra.BigOperators.Intervals

/-! Actual finite-tail source blocks and their independent-noise distributions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical BigOperators ENNReal
namespace PadicHua

/-- Every coordinate of a finite-tail source parameter is finite. -/
theorem spectrum_coordinate_ne_bot_of_finite_tail (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) (j : ℕ) : k.val j ≠ ⊥ := by
  have h := tailExponent_le_coordinate k j
  rw [hc] at h
  exact ne_bot_of_le_ne_bot WithBot.coe_ne_bot h

/-- Every prescribed finite block of coordinates stabilizes exactly at a finite-tail limit. -/
theorem eventually_spectrum_prefix_eq_of_finite_tail (K : ℕ → Delta) (k : Delta)
    (hK : Tendsto K atTop (𝓝 k)) (c : ℤ) (hc : tailExponent k = (c : Exponent)) (R : ℕ) :
    ∀ᶠ n in atTop, ∀ j : Fin R, (K n).val j.val = k.val j.val := by
  have hcoord (j : ℕ) : Tendsto (fun n => (K n).val j) atTop (𝓝 (k.val j)) :=
    (continuous_apply j).tendsto k.val |>.comp (continuous_subtype_val.tendsto k |>.comp hK)
  apply eventually_all.mpr
  intro j
  cases he : k.val j.val using WithBot.recBotCoe with
  | bot => exact False.elim (spectrum_coordinate_ne_bot_of_finite_tail k c hc j.val he)
  | coe z =>
    have ht := hcoord j.val
    rw [he, WithBot.nhds_coe, nhds_discrete, Filter.map_pure] at ht
    simpa only [he] using Filter.tendsto_pure.mp ht

/-- A finite-tail parameter consists of a finite strict upper prefix followed by
permanently constant coordinates equal to its tail. -/
theorem exists_finite_tail_prefix (k : Delta) (c : ℤ) (hc : tailExponent k = (c : Exponent)) :
    ∃ b : ℕ, (∀ j : ℕ, j < b ↔ (c : Exponent) < k.val j) ∧
      ∀ j : ℕ, b ≤ j → k.val j = (c : Exponent) := by
  obtain ⟨b, hb⟩ := exists_spectrum_threshold_prefix_of_tail_le k c hc.le
  refine ⟨b, hb, fun j hj => le_antisymm ?_ ?_⟩
  · exact le_of_not_gt (fun h => by have := (hb j).mpr h; omega)
  · simpa only [hc] using tailExponent_le_coordinate k j

/-- The noise coordinates of one consecutive rank-one summand block. -/
def summandNoiseBlock (b R : ℕ) : Set NoiseIndex :=
  {z | z.1 ≠ 2 ∧ b ≤ z.2.1 ∧ z.2.1 < b + R}

variable (p : ℕ) [Fact p.Prime]

local instance finiteTail_finMat_measurableAdd (N : ℕ) : MeasurableAdd₂ (FinMat p N) :=
  inferInstanceAs (MeasurableAdd₂ (Fin N → Fin N → ℚ_[p]))

/-- Erase the X/Y coordinates of a displayed consecutive summand block. -/
def eraseSummandNoiseBlock (b R : ℕ) (ω : Noise p) : Noise p :=
  fun z => if z ∈ summandNoiseBlock b R then 0 else ω z

theorem measurable_eraseSummandNoiseBlock (b R : ℕ) :
    Measurable (eraseSummandNoiseBlock p b R) := by
  apply Measurable.of_eval
  intro z
  unfold eraseSummandNoiseBlock
  split_ifs <;> fun_prop

/-- The actual integral rank-one sum contributed by a displayed source summand block. -/
def rankOneNoiseBlock (N b R : ℕ) (ω : Noise p) : Fin N → Fin N → ℤ_[p] :=
  fun i j => ∑ t : Fin R, ω (0, b + t.val, i.val) * ω (1, b + t.val, j.val)

theorem measurable_rankOneNoiseBlock (N b R : ℕ) : Measurable (rankOneNoiseBlock p N b R) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold rankOneNoiseBlock
  fun_prop

/-- The selected rank-one block is independent of every coordinate remaining
after that block is erased from the actual product noise. -/
theorem rankOneNoiseBlock_indep_erase (N b R : ℕ) :
    IndepFun (rankOneNoiseBlock p N b R) (eraseSummandNoiseBlock p b R) (noiseLaw p) := by
  let S := summandNoiseBlock b R
  have hmem0 (t : Fin R) (i : Fin N) : (0, b + t.val, i.val) ∈ S := by
    simp only [S, summandNoiseBlock, Set.mem_ofPred_eq]
    exact ⟨by decide, by omega, by have := t.isLt; omega⟩
  have hmem1 (t : Fin R) (j : Fin N) : (1, b + t.val, j.val) ∈ S := by
    simp only [S, summandNoiseBlock, Set.mem_ofPred_eq]
    exact ⟨by decide, by omega, by have := t.isLt; omega⟩
  let getBlock : (S → ℤ_[p]) → Fin N → Fin N → ℤ_[p] := fun x i j =>
    ∑ t : Fin R, x ⟨(0, b + t.val, i.val), hmem0 t i⟩ *
      x ⟨(1, b + t.val, j.val), hmem1 t j⟩
  let getRest : ((Sᶜ : Set NoiseIndex) → ℤ_[p]) → Noise p := fun x z =>
    if hz : z ∈ S then 0 else x ⟨z, hz⟩
  have hBlock : Measurable getBlock := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    dsimp [getBlock]
    fun_prop
  have hRest : Measurable getRest := by
    apply Measurable.of_eval
    intro z
    dsimp [getRest]
    split_ifs <;> fun_prop
  have hind : iIndepFun (fun z : NoiseIndex => fun ω : Noise p => ω z) (noiseLaw p) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hr := hind.indepFun_set S Sᶜ disjoint_compl_right (fun _ => measurable_pi_apply _)
  convert hr.comp hBlock hRest using 1 <;> rfl

/-- Disjoint collections of coordinates of the actual noise remain independent
as whole (possibly infinite) coordinate families. -/
theorem noise_coordinate_families_indep {I J : Type*} (u : I → NoiseIndex) (v : J → NoiseIndex)
    (huv : Disjoint (Set.range u) (Set.range v)) :
    IndepFun (fun ω : Noise p => fun i => ω (u i))
      (fun ω : Noise p => fun j => ω (v j)) (noiseLaw p) := by
  have hind : iIndepFun (fun z : NoiseIndex => fun ω : Noise p => ω z) (noiseLaw p) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hr := hind.indepFun_set (Set.range u) (Set.range v) huv (fun _ => measurable_pi_apply _)
  exact hr.comp (measurable_pi_iff.mpr (fun i => measurable_pi_apply ⟨u i, ⟨i, rfl⟩⟩))
    (measurable_pi_iff.mpr (fun j => measurable_pi_apply ⟨v j, ⟨j, rfl⟩⟩))

/-- Any injectively selected finite noise rectangle has exactly product integral Haar law. -/
theorem noiseLaw_map_rectangle_of_injective (m n : ℕ)
    (u : Fin m × Fin n → NoiseIndex) (hu : Function.Injective u) :
    (noiseLaw p).map (fun ω : Noise p => fun i : Fin m => fun j : Fin n => ω (u (i, j))) =
      rankOneRectangleHaar p m n := by
  have hflat := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : NoiseIndex => integerHaar p) hu
  calc
    _ = ((noiseLaw p).map (fun ω z => ω (u z))).map
        (MeasurableEquiv.curry (Fin m) (Fin n) ℤ_[p]) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [noiseLaw, hflat, Measure.infinitePi_map_curry
        (fun _ : Fin m => fun _ : Fin n => integerHaar p)]
      simp only [Measure.infinitePi_eq_pi, rankOneRectangleHaar]

/-- The displayed actual source block has the genuine independent rectangular
rank-one law, with the same law for every starting summand index. -/
theorem noiseLaw_map_rankOneNoiseBlock (N b R : ℕ) :
    (noiseLaw p).map (rankOneNoiseBlock p N b R) = rankOneRectangleLaw p N N R := by
  let u : Fin N × Fin R → NoiseIndex := fun z => (0, b + z.2.val, z.1.val)
  let v : Fin R × Fin N → NoiseIndex := fun z => (1, b + z.1.val, z.2.val)
  have hu : Function.Injective u := by
    intro x y h
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun z : NoiseIndex => z.2.2) h
    · apply Fin.ext
      have := congrArg (fun z : NoiseIndex => z.2.1) h
      dsimp [u] at this
      omega
  have hv : Function.Injective v := by
    intro x y h
    apply Prod.ext
    · apply Fin.ext
      have := congrArg (fun z : NoiseIndex => z.2.1) h
      dsimp [v] at this
      omega
    · apply Fin.ext
      exact congrArg (fun z : NoiseIndex => z.2.2) h
  have huv : Disjoint (Set.range u) (Set.range v) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, rfl⟩ ⟨y, h⟩
    have hf := congrArg (fun z : NoiseIndex => z.1) h
    norm_num [u, v] at hf
  let X : Noise p → Fin N → Fin R → ℤ_[p] := fun ω i t => ω (u (i, t))
  let Y : Noise p → Fin R → Fin N → ℤ_[p] := fun ω t j => ω (v (t, j))
  have hXY : IndepFun X Y (noiseLaw p) := by
    have h := noise_coordinate_families_indep p u v huv
    exact h.comp (by fun_prop : Measurable (MeasurableEquiv.curry (Fin N) (Fin R) ℤ_[p]))
      (by fun_prop : Measurable (MeasurableEquiv.curry (Fin R) (Fin N) ℤ_[p]))
  have hXM : Measurable X := by dsimp [X]; fun_prop
  have hYM : Measurable Y := by dsimp [Y]; fun_prop
  have hlaw : (noiseLaw p).map (fun ω => (X ω, Y ω)) =
      (rankOneRectangleHaar p N R).prod (rankOneRectangleHaar p R N) := by
    rw [hXY.map_prod_eq_prod_map_map hXM.aemeasurable hYM.aemeasurable,
      noiseLaw_map_rectangle_of_injective p N R u hu, noiseLaw_map_rectangle_of_injective p R N v hv]
  rw [rankOneRectangleLaw, ← hlaw, Measure.map_map (by fun_prop [rankOneRectangleMap])
    (hXM.prodMk hYM)]
  rfl

/-- A genuine equal-coefficient source block splits off exactly, provided the
source cutoff includes that block. The remaining matrix uses only erased-block noise. -/
theorem randomEntry_split_equal_coefficient_block (k : Delta) (c : ℤ)
    (hc : tailExponent k < (c : Exponent)) (b R N : ℕ)
    (hblock : ∀ t : ℕ, b ≤ t → t < b + R → k.val t = (c : Exponent))
    (ω : Noise p) (i j : Fin N) :
    randomEntry p k ω i.val j.val =
      randomEntry p k (eraseSummandNoiseBlock p b R ω) i.val j.val +
        diagEntry p (c : Exponent) * (rankOneNoiseBlock p N b R ω i j : ℚ_[p]) := by
  let F : ℕ → ℚ_[p] := fun t => if t ∈ Finset.Ico b (b + R) then
    diagEntry p (c : Exponent) * (ω (0, t, i.val) : ℚ_[p]) * (ω (1, t, j.val) : ℚ_[p]) else 0
  have hterm (t : ℕ) : thresholdSourceTerm p k ω i.val j.val t =
      thresholdSourceTerm p k (eraseSummandNoiseBlock p b R ω) i.val j.val t + F t := by
    by_cases ht : t ∈ Finset.Ico b (b + R)
    · have htb := (Finset.mem_Ico.mp ht).1
      have htr := (Finset.mem_Ico.mp ht).2
      simp [thresholdSourceTerm, eraseSummandNoiseBlock, summandNoiseBlock, F,
        htb, htr, hblock t htb htr, hc]
    · have hnot : ¬(b ≤ t ∧ t < b + R) := by simpa only [Finset.mem_Ico] using ht
      simp [thresholdSourceTerm, eraseSummandNoiseBlock, summandNoiseBlock, F, hnot]
  have hF : Summable F := summable_of_ne_finset_zero (s := Finset.Ico b (b + R))
    (fun t ht => by dsimp only [F]; exact ite_eq_right ht)
  have hsum : (∑' t, F t) =
      diagEntry p (c : Exponent) * (rankOneNoiseBlock p N b R ω i j : ℚ_[p]) := by
    rw [tsum_eq_sum (s := Finset.Ico b (b + R)) (fun t ht => by dsimp only [F]; exact ite_eq_right ht)]
    simp only [F, Finset.sum_ite_mem, Finset.inter_self]
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
    simp only [rankOneNoiseBlock, PadicInt.coe_sum, PadicInt.coe_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    ring
  have hseries : (∑' t, thresholdSourceTerm p k ω i.val j.val t) =
      (∑' t, thresholdSourceTerm p k (eraseSummandNoiseBlock p b R ω) i.val j.val t) +
        diagEntry p (c : Exponent) * (rankOneNoiseBlock p N b R ω i j : ℚ_[p]) := by
    simp_rw [hterm]
    have hs : Summable (thresholdSourceTerm p k (eraseSummandNoiseBlock p b R ω) i.val j.val) :=
      ergodicSeries_converges p k (eraseSummandNoiseBlock p b R ω) i.val j.val
    rw [hs.tsum_add hF, hsum]
  change (∑' t, thresholdSourceTerm p k ω i.val j.val t) + _ =
    ((∑' t, thresholdSourceTerm p k (eraseSummandNoiseBlock p b R ω) i.val j.val t) + _) + _
  rw [hseries]
  have hW : eraseSummandNoiseBlock p b R ω (2, i.val, j.val) = ω (2, i.val, j.val) := by
    simp [eraseSummandNoiseBlock, summandNoiseBlock]
  rw [hW]
  ring

/-- Uniform event error is preserved by adjoining independent probability noise
and applying any measurable map to the pair. -/
theorem uniform_event_error_prod_map {G E F : Type*}
    [MeasurableSpace G] [MeasurableSpace E] [MeasurableSpace F]
    (μ H : Measure G) [SFinite μ] [SFinite H] (ρ : Measure E) [IsProbabilityMeasure ρ]
    (ε : ℝ≥0∞)
    (herr : ∀ A : Set G, MeasurableSet A → μ A ≤ H A + ε ∧ H A ≤ μ A + ε)
    (f : G × E → F) (hf : Measurable f) (A : Set F) (hA : MeasurableSet A) :
    ((μ.prod ρ).map f) A ≤ ((H.prod ρ).map f) A + ε ∧
      ((H.prod ρ).map f) A ≤ ((μ.prod ρ).map f) A + ε := by
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA,
    Measure.prod_apply_symm (hA.preimage hf), Measure.prod_apply_symm (hA.preimage hf)]
  have hpoint (y : E) := herr ((fun x => f (x, y)) ⁻¹' A)
    (hA.preimage (hf.comp (measurable_id.prodMk measurable_const)))
  have hconst : (∫⁻ _y : E, ε ∂ρ) = ε := by simp
  constructor
  · calc
      _ ≤ ∫⁻ y : E, H ((fun x => (x, y)) ⁻¹' (f ⁻¹' A)) + ε ∂ρ :=
        lintegral_mono (fun y => (hpoint y).1)
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
  · calc
      _ ≤ ∫⁻ y : E, μ ((fun x => (x, y)) ⁻¹' (f ⁻¹' A)) + ε ∂ρ :=
        lintegral_mono (fun y => (hpoint y).2)
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp

/-- Add a scaled integral block to the actual source matrix on the remaining noise. -/
def scaledBlockSourceMap (k : Delta) (c : ℤ) (N : ℕ)
    (z : (Fin N → Fin N → ℤ_[p]) × Noise p) : FinMat p N :=
  fun i j => randomEntry p k z.2 i.val j.val + diagEntry p (c : Exponent) * (z.1 i j : ℚ_[p])

theorem measurable_scaledBlockSourceMap (k : Delta) (c : ℤ) (N : ℕ) :
    Measurable (scaledBlockSourceMap p k c N) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold scaledBlockSourceMap
  have hr : Measurable (fun z : (Fin N → Fin N → ℤ_[p]) × Noise p =>
      randomEntry p k z.2 i.val j.val) :=
    (measurable_pi_apply j.val).comp ((measurable_pi_apply i.val).comp
      ((randomEntry_measurable p k).comp measurable_snd))
  exact hr.add (measurable_const.mul (by fun_prop))

/-- The actual finite corner law splits into the genuine rank-one block law and
independent remaining noise whenever the source cutoff includes the block. -/
theorem ergodicLaw_corner_split_equal_block (k : Delta) (c : ℤ)
    (hc : tailExponent k < (c : Exponent)) (b R N : ℕ)
    (hblock : ∀ t : ℕ, b ≤ t → t < b + R → k.val t = (c : Exponent)) :
    (ergodicLaw p k).map (corner p N) =
      ((rankOneRectangleLaw p N N R).prod ((noiseLaw p).map (eraseSummandNoiseBlock p b R))).map
        (scaledBlockSourceMap p k c N) := by
  have hpair := (rankOneNoiseBlock_indep_erase p N b R).map_prod_eq_prod_map_map
    (measurable_rankOneNoiseBlock p N b R).aemeasurable
    (measurable_eraseSummandNoiseBlock p b R).aemeasurable
  rw [noiseLaw_map_rankOneNoiseBlock] at hpair
  rw [← hpair, Measure.map_map (measurable_scaledBlockSourceMap p k c N)
    ((measurable_rankOneNoiseBlock p N b R).prodMk (measurable_eraseSummandNoiseBlock p b R)),
    ergodicLaw, Measure.map_map (measurable_corner p N) (randomEntry_measurable p k)]
  congr 1
  funext ω
  ext i j
  exact randomEntry_split_equal_coefficient_block p k c hc b R N hblock ω i j

/-- The actual corner law is uniformly close to the law obtained by replacing
one included equal-coefficient block by independent integral Haar noise. -/
theorem ergodicLaw_corner_equal_block_event_bound (k : Delta) (c : ℤ)
    (hc : tailExponent k < (c : Exponent)) (b R N : ℕ)
    (hblock : ∀ t : ℕ, b ≤ t → t < b + R → k.val t = (c : Exponent))
    (A : Set (FinMat p N)) (hA : MeasurableSet A) :
    ((ergodicLaw p k).map (corner p N)) A ≤
      (((rankOneRectangleHaar p N N).prod ((noiseLaw p).map (eraseSummandNoiseBlock p b R))).map
        (scaledBlockSourceMap p k c N)) A +
        rankOneRectangleHaar p R N (rankOneUnitFrame p N R)ᶜ ∧
    (((rankOneRectangleHaar p N N).prod ((noiseLaw p).map (eraseSummandNoiseBlock p b R))).map
        (scaledBlockSourceMap p k c N)) A ≤
      ((ergodicLaw p k).map (corner p N)) A +
        rankOneRectangleHaar p R N (rankOneUnitFrame p N R)ᶜ := by
  have : SFinite (rankOneRectangleLaw p N N R) := by unfold rankOneRectangleLaw; infer_instance
  rw [ergodicLaw_corner_split_equal_block p k c hc b R N hblock]
  exact uniform_event_error_prod_map (rankOneRectangleLaw p N N R) (rankOneRectangleHaar p N N)
    ((noiseLaw p).map (eraseSummandNoiseBlock p b R)) _ (rankOneRectangleLaw_event_bound p N N R)
    (scaledBlockSourceMap p k c N) (measurable_scaledBlockSourceMap p k c N) A hA

/-- A finite integral rectangle embedded at one source scale. -/
def scaledIntegralRectangle (c : ℤ) (N : ℕ) (t : Fin N → Fin N → ℤ_[p]) : FinMat p N :=
  fun i j => diagEntry p (c : Exponent) * (t i j : ℚ_[p])

theorem measurable_scaledIntegralRectangle (c : ℤ) (N : ℕ) :
    Measurable (scaledIntegralRectangle p c N) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold scaledIntegralRectangle
  fun_prop

theorem measurable_add_scaledIntegralRectangle (c : ℤ) (N : ℕ) (A : FinMat p N) :
    Measurable (fun t => A + scaledIntegralRectangle p c N t) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun t : Fin N → Fin N → ℤ_[p] =>
    A i j + diagEntry p (c : Exponent) * (t i j : ℚ_[p]))
  fun_prop

/-- Scaled integral Haar makes the same translated law at any two points that
differ by an integral rectangle at that scale. -/
theorem scaled_integral_haar_add_point_eq (c : ℤ) (N : ℕ) (A B : FinMat p N)
    (hAB : ∀ i j, ‖(p : ℚ_[p]) ^ c * (A i j - B i j)‖ ≤ 1) :
    (rankOneRectangleHaar p N N).map (fun t => A + scaledIntegralRectangle p c N t) =
      (rankOneRectangleHaar p N N).map (fun t => B + scaledIntegralRectangle p c N t) := by
  let t : Fin N → Fin N → ℤ_[p] := fun i j =>
    ⟨(p : ℚ_[p]) ^ c * (A i j - B i j), hAB i j⟩
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ht : scaledIntegralRectangle p c N t = A - B := by
    ext i j
    change (p : ℚ_[p]) ^ (-c) * ((p : ℚ_[p]) ^ c * (A i j - B i j)) = _
    rw [zpow_neg, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hp), one_mul]
    rfl
  have hshift : (rankOneRectangleHaar p N N).map (fun x => x + t) =
      rankOneRectangleHaar p N N := map_add_right_eq_self _ t
  calc
    _ = ((rankOneRectangleHaar p N N).map (fun x => x + t)).map
        (fun x => B + scaledIntegralRectangle p c N x) := by
      rw [Measure.map_map (measurable_add_scaledIntegralRectangle p c N B)
        (by fun_prop)]
      congr 1
      funext x
      ext i j
      have hte := congrArg (fun M : FinMat p N => M i j) ht
      change diagEntry p (c : Exponent) * (t i j : ℚ_[p]) = A i j - B i j at hte
      change A i j + diagEntry p (c : Exponent) * (x i j : ℚ_[p]) =
        B i j + diagEntry p (c : Exponent) * ((x i j : ℚ_[p]) + (t i j : ℚ_[p]))
      rw [mul_add, hte]
      ring
    _ = _ := by rw [hshift]

/-- Replace the source by another source with the same high prefix inside an
independent scaled Haar convolution. -/
theorem scaledHaar_sourceMap_eq_of_shared_prefix (k l : Delta) (c : ℤ) (b N : ℕ)
    (hk : tailExponent k ≤ (c : Exponent)) (hl : tailExponent l ≤ (c : Exponent))
    (hrk : ∀ j : ℕ, j < b ↔ (c : Exponent) < k.val j)
    (hrl : ∀ j : ℕ, j < b ↔ (c : Exponent) < l.val j)
    (hprefix : ∀ j : Fin b, k.val j.val = l.val j.val)
    (ρ : Measure (Noise p)) [IsProbabilityMeasure ρ] :
    ((rankOneRectangleHaar p N N).prod ρ).map (scaledBlockSourceMap p k c N) =
      ((rankOneRectangleHaar p N N).prod ρ).map (scaledBlockSourceMap p l c N) := by
  ext A hA
  rw [Measure.map_apply (measurable_scaledBlockSourceMap p k c N) hA,
    Measure.map_apply (measurable_scaledBlockSourceMap p l c N) hA,
    Measure.prod_apply_symm (hA.preimage (measurable_scaledBlockSourceMap p k c N)),
    Measure.prod_apply_symm (hA.preimage (measurable_scaledBlockSourceMap p l c N))]
  apply lintegral_congr
  intro ω
  have hpnt := congrArg (fun μ : Measure (FinMat p N) => μ A)
    (scaled_integral_haar_add_point_eq p c N (corner p N (randomEntry p k ω))
      (corner p N (randomEntry p l ω)) (fun i j =>
        norm_scaled_randomEntry_sub_le_one_of_shared_prefix p k l c b hk hl hrk hrl hprefix ω i.val j.val))
  rw [Measure.map_apply (measurable_add_scaledIntegralRectangle p c N _) hA,
    Measure.map_apply (measurable_add_scaledIntegralRectangle p c N _) hA] at hpnt
  exact hpnt

/-- A finite matrix of Gaussian-noise translations in mode two. -/
def finiteGaussianShift (N : ℕ) (t : Fin N → Fin N → ℤ_[p]) : Noise p :=
  fun z => if z.1 = 2 then if hi : z.2.1 < N then
    if hj : z.2.2 < N then t ⟨z.2.1, hi⟩ ⟨z.2.2, hj⟩ else 0 else 0 else 0

/-- Translating Gaussian noise gives an exact scaled translation of the actual corner. -/
theorem corner_randomEntry_add_finiteGaussianShift (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) (N : ℕ) (t : Fin N → Fin N → ℤ_[p]) (ω : Noise p) :
    corner p N (randomEntry p k (ω + finiteGaussianShift p N t)) =
      corner p N (randomEntry p k ω) + scaledIntegralRectangle p c N t := by
  ext i j
  simp only [corner, randomEntry, Pi.add_apply, finiteGaussianShift]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    ite_false, add_zero, ite_true, dite_eq_left i.isLt, dite_eq_left j.isLt]
  simp only [PadicInt.coe_add, hc, scaledIntegralRectangle, Matrix.add_apply]
  simp only [corner, randomEntry, hc]
  ring

/-- The actual finite-tail source law absorbs every fixed independent scaled integral shift. -/
theorem noiseLaw_map_corner_randomEntry_add_scaled (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) (N : ℕ) (t : Fin N → Fin N → ℤ_[p]) :
    (noiseLaw p).map (fun ω => corner p N (randomEntry p k ω) + scaledIntegralRectangle p c N t) =
      (ergodicLaw p k).map (corner p N) := by
  have hshift : (noiseLaw p).map (fun ω => ω + finiteGaussianShift p N t) = noiseLaw p :=
    map_add_right_eq_self _ _
  have hcomp : (fun ω => corner p N (randomEntry p k ω) + scaledIntegralRectangle p c N t) =
      (corner p N ∘ randomEntry p k) ∘ (fun ω => ω + finiteGaussianShift p N t) := by
    funext ω
    exact (corner_randomEntry_add_finiteGaussianShift p k c hc N t ω).symm
  rw [hcomp, ← Measure.map_map ((measurable_corner p N).comp (randomEntry_measurable p k))
    (by fun_prop), hshift, ergodicLaw, Measure.map_map (measurable_corner p N) (randomEntry_measurable p k)]

/-- Erasing a block equal to the finite tail changes no actual source entry:
the summation cutoff omits the whole block. -/
theorem randomEntry_erase_block_of_tail_eq (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) (b R : ℕ)
    (hblock : ∀ t : ℕ, b ≤ t → t < b + R → k.val t = (c : Exponent)) (ω : Noise p) :
    randomEntry p k (eraseSummandNoiseBlock p b R ω) = randomEntry p k ω := by
  funext i j
  have hW : eraseSummandNoiseBlock p b R ω (2, i, j) = ω (2, i, j) := by
    simp [eraseSummandNoiseBlock, summandNoiseBlock]
  simp only [randomEntry, hW]
  congr 1
  apply tsum_congr
  intro t
  by_cases ht : b ≤ t ∧ t < b + R
  · rw [hc, hblock t ht.1 ht.2]
    simp
  · simp [eraseSummandNoiseBlock, summandNoiseBlock, ht]

/-- Independent scaled integral Haar leaves every actual finite-tail corner law unchanged. -/
theorem scaledHaar_sourceMap_finite_tail (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) (N : ℕ) :
    ((rankOneRectangleHaar p N N).prod (noiseLaw p)).map (scaledBlockSourceMap p k c N) =
      (ergodicLaw p k).map (corner p N) := by
  ext A hA
  rw [Measure.map_apply (measurable_scaledBlockSourceMap p k c N) hA,
    Measure.prod_apply (hA.preimage (measurable_scaledBlockSourceMap p k c N))]
  have hpoint (t : Fin N → Fin N → ℤ_[p]) :
      noiseLaw p ((fun ω => (t, ω)) ⁻¹' (scaledBlockSourceMap p k c N) ⁻¹' A) =
        ((ergodicLaw p k).map (corner p N)) A := by
    have h := congrArg (fun μ : Measure (FinMat p N) => μ A)
      (noiseLaw_map_corner_randomEntry_add_scaled p k c hc N t)
    rw [Measure.map_apply (by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      exact ((measurable_pi_apply j.val).comp ((measurable_pi_apply i.val).comp
        (randomEntry_measurable p k))).add measurable_const) hA] at h
    exact h
  simp only [hpoint]
  simp

/-- The Haar replacement remains the actual finite-tail corner law even when
the unused equal-tail source block is erased from the remaining noise. -/
theorem scaledHaar_sourceMap_erased_finite_tail (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) (b R N : ℕ)
    (hblock : ∀ t : ℕ, b ≤ t → t < b + R → k.val t = (c : Exponent)) :
    ((rankOneRectangleHaar p N N).prod ((noiseLaw p).map (eraseSummandNoiseBlock p b R))).map
      (scaledBlockSourceMap p k c N) = (ergodicLaw p k).map (corner p N) := by
  have hprod := Measure.map_prod_map (rankOneRectangleHaar p N N) (noiseLaw p)
    measurable_id (measurable_eraseSummandNoiseBlock p b R)
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map (measurable_scaledBlockSourceMap p k c N)
    (measurable_id.prodMap (measurable_eraseSummandNoiseBlock p b R))]
  have hcomp : scaledBlockSourceMap p k c N ∘ Prod.map id (eraseSummandNoiseBlock p b R) =
      scaledBlockSourceMap p k c N := by
    funext z
    ext i j
    apply congrArg (fun v => v + diagEntry p (c : Exponent) * (z.1 i j : ℚ_[p]))
    exact congrArg (fun Z : InfMat p => Z i.val j.val)
      (randomEntry_erase_block_of_tail_eq p k c hc b R hblock z.2)
  rw [hcomp, scaledHaar_sourceMap_finite_tail p k c hc N]

/-- Actual source maps with the same finite tail and the same strict upper
prefix coincide exactly; no approximation or distributional premise is used. -/
theorem randomEntry_eq_of_same_finite_tail_prefix (k l : Delta) (c : ℤ)
    (hk : tailExponent k = (c : Exponent)) (hl : tailExponent l = (c : Exponent)) (b : ℕ)
    (hrk : ∀ j : ℕ, j < b ↔ (c : Exponent) < k.val j)
    (hrl : ∀ j : ℕ, j < b ↔ (c : Exponent) < l.val j)
    (hprefix : ∀ j : Fin b, k.val j.val = l.val j.val) : randomEntry p k = randomEntry p l := by
  funext ω i j
  simp only [randomEntry, hk, hl]
  congr 1
  apply tsum_congr
  intro t
  by_cases ht : t < b
  · rw [hprefix ⟨t, ht⟩]
  · have hnk : ¬(c : Exponent) < k.val t := fun h => ht ((hrk t).mpr h)
    have hnl : ¬(c : Exponent) < l.val t := fun h => ht ((hrl t).mpr h)
    simp only [hnk, hnl, ite_false]

/-- A source sharing a finite-tail limit's strict upper prefix and a block of
its tail coefficient has corner-event error bounded by the genuine bad-frame probability. -/
theorem ergodicLaw_corner_event_bound_of_equal_tail_block (k l : Delta) (c : ℤ)
    (hk : tailExponent k ≤ (c : Exponent)) (hl : tailExponent l = (c : Exponent))
    (b R N : ℕ) (hrk : ∀ j : ℕ, j < b ↔ (c : Exponent) < k.val j)
    (hrl : ∀ j : ℕ, j < b ↔ (c : Exponent) < l.val j)
    (hprefix : ∀ j : Fin b, k.val j.val = l.val j.val)
    (hblock : ∀ t : ℕ, b ≤ t → t < b + R → k.val t = (c : Exponent))
    (A : Set (FinMat p N)) (hA : MeasurableSet A) :
    ((ergodicLaw p k).map (corner p N)) A ≤ ((ergodicLaw p l).map (corner p N)) A +
      rankOneRectangleHaar p R N (rankOneUnitFrame p N R)ᶜ ∧
    ((ergodicLaw p l).map (corner p N)) A ≤ ((ergodicLaw p k).map (corner p N)) A +
      rankOneRectangleHaar p R N (rankOneUnitFrame p N R)ᶜ := by
  by_cases hstrict : tailExponent k < (c : Exponent)
  · have h := ergodicLaw_corner_equal_block_event_bound p k c hstrict b R N hblock A hA
    have hreplace := scaledHaar_sourceMap_eq_of_shared_prefix p k l c b N hk hl.le hrk hrl hprefix
      ((noiseLaw p).map (eraseSummandNoiseBlock p b R))
    have hblockl (t : ℕ) (htb : b ≤ t) (_htr : t < b + R) : l.val t = (c : Exponent) := by
      apply le_antisymm
      · exact le_of_not_gt (fun h => by have := (hrl t).mpr h; omega)
      · simpa only [hl] using tailExponent_le_coordinate l t
    rw [hreplace, scaledHaar_sourceMap_erased_finite_tail p l c hl b R N hblockl] at h
    exact h
  · have hktail : tailExponent k = (c : Exponent) := le_antisymm hk (le_of_not_gt hstrict)
    have hmap : ergodicLaw p k = ergodicLaw p l := by
      unfold ergodicLaw
      rw [randomEntry_eq_of_same_finite_tail_prefix p k l c hktail hl b hrk hrl hprefix]
    rw [hmap]
    exact ⟨le_add_right le_rfl, le_add_right le_rfl⟩

/-- At a finite-tail parameter, the actual finite-corner laws converge uniformly
over all measurable events. -/
theorem eventually_ergodicLaw_corner_uniform_event_finite_tail (K : ℕ → Delta) (k : Delta)
    (hK : Tendsto K atTop (𝓝 k)) (c : ℤ) (hc : tailExponent k = (c : Exponent))
    (N : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Set (FinMat p N), MeasurableSet A →
      ((ergodicLaw p (K n)).map (corner p N)) A ≤ ((ergodicLaw p k).map (corner p N)) A + ε ∧
      ((ergodicLaw p k).map (corner p N)) A ≤ ((ergodicLaw p (K n)).map (corner p N)) A + ε := by
  obtain ⟨b, hb, htail⟩ := exists_finite_tail_prefix k c hc
  have hbad := (tendsto_rankOne_badFrame p N).eventually (Iio_mem_nhds hε)
  obtain ⟨R, hRpos, hRbad⟩ := ((eventually_ge_atTop 1).and hbad).exists
  have hstable := eventually_spectrum_prefix_eq_of_finite_tail K k hK c hc (b + R)
  filter_upwards [hstable] with n hn A hA
  have hR : 0 < R := by omega
  have hprefix : ∀ j : Fin b, (K n).val j.val = k.val j.val :=
    fun j => hn ⟨j.val, by have := j.isLt; omega⟩
  have hnext : (K n).val b = (c : Exponent) := by
    rw [hn ⟨b, by omega⟩, htail b le_rfl]
  have hkn : tailExponent (K n) ≤ (c : Exponent) :=
    (tailExponent_le_coordinate (K n) b).trans hnext.le
  have hrn (j : ℕ) : j < b ↔ (c : Exponent) < (K n).val j := by
    by_cases hj : j < b
    · rw [hprefix ⟨j, hj⟩]
      exact hb j
    · have hle : (K n).val j ≤ (c : Exponent) :=
        ((K n).property (show b ≤ j by omega)).trans hnext.le
      exact iff_of_false hj (not_lt_of_ge hle)
  have hblock (t : ℕ) (htb : b ≤ t) (htr : t < b + R) : (K n).val t = (c : Exponent) := by
    rw [hn ⟨t, htr⟩, htail t htb]
  have h := ergodicLaw_corner_event_bound_of_equal_tail_block p (K n) k c hkn hc b R N
    hrn hb hprefix hblock A hA
  exact ⟨h.1.trans (add_le_add le_rfl hRbad.le), h.2.trans (add_le_add le_rfl hRbad.le)⟩

/-- Every measurable corner event has convergent probability at a finite-tail parameter. -/
theorem tendsto_ergodicLaw_corner_event_finite_tail (K : ℕ → Delta) (k : Delta)
    (hK : Tendsto K atTop (𝓝 k)) (c : ℤ) (hc : tailExponent k = (c : Exponent))
    (N : ℕ) (A : Set (FinMat p N)) (hA : MeasurableSet A) :
    Tendsto (fun n => ((ergodicLaw p (K n)).map (corner p N)) A) atTop
      (𝓝 (((ergodicLaw p k).map (corner p N)) A)) := by
  apply ENNReal.tendsto_nhds_of_Icc
  intro ε hε
  filter_upwards [eventually_ergodicLaw_corner_uniform_event_finite_tail p K k hK c hc N hε]
    with n hn
  exact ⟨tsub_le_iff_right.mpr (hn A hA).2, (hn A hA).1⟩

/-- Actual finite-corner laws converge weakly at every finite-tail parameter. -/
theorem tendsto_ergodicLaw_corner_finite_tail (K : ℕ → Delta) (k : Delta)
    (hK : Tendsto K atTop (𝓝 k)) (c : ℤ) (hc : tailExponent k = (c : Exponent)) (N : ℕ) :
    Tendsto (β := ProbabilityMeasure (FinMat p N))
      (fun n => ProbabilityMeasure.map (⟨ergodicLaw p (K n), inferInstance⟩ : ProbabilityMeasure (InfMat p)) (corner p N))
      atTop (𝓝 (ProbabilityMeasure.map (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p)) (corner p N))) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro A hA
  have ht := tendsto_ergodicLaw_corner_event_finite_tail p K k hK c hc N A hA.measurableSet
  exact le_of_eq ht.liminf_eq.symm

/-- Weak convergence of the actual infinite source probability laws at finite tails. -/
theorem tendsto_ergodicLaw_of_finite_tail (K : ℕ → Delta) (k : Delta)
    (hK : Tendsto K atTop (𝓝 k)) (c : ℤ) (hc : tailExponent k = (c : Exponent)) :
    Tendsto (β := ProbabilityMeasure (InfMat p))
      (fun n => (⟨ergodicLaw p (K n), inferInstance⟩ : ProbabilityMeasure (InfMat p)))
      atTop (𝓝 (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p))) := by
  obtain ⟨b, hb⟩ := eventually_ergodicLaw_common_compact_of_parameter_tendsto p K k hK
  apply tendsto_probabilityMeasure_of_corner_tendsto_of_common_compact p
    (fun n => (⟨ergodicLaw p (K n), inferInstance⟩ : ProbabilityMeasure (InfMat p)))
    (⟨ergodicLaw p k, inferInstance⟩ : ProbabilityMeasure (InfMat p))
    (isCompact_entryBound p ((p : ℝ) ^ b)) hb
  intro N _hN
  exact tendsto_ergodicLaw_corner_finite_tail p K k hK c hc N

/-- The actual probability-law map is weakly continuous at every finite-tail parameter. -/
theorem continuousAt_ergodicLaw_of_finite_tail (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) :
    ContinuousAt (Y := ProbabilityMeasure (InfMat p))
      (fun l : Delta => ⟨ergodicLaw p l, inferInstance⟩) k := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro K hK
  exact tendsto_ergodicLaw_of_finite_tail p K k hK c hc

/-- The actual source parameter-to-probability-law map is weakly continuous on all Delta. -/
theorem continuous_ergodicLaw :
    Continuous (Y := ProbabilityMeasure (InfMat p))
      (fun k : Delta => ⟨ergodicLaw p k, inferInstance⟩) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  cases hc : tailExponent k using WithBot.recBotCoe with
  | bot => exact continuousAt_ergodicLaw_of_tail_bot p k hc
  | coe c => exact continuousAt_ergodicLaw_of_finite_tail p k c hc

end PadicHua
