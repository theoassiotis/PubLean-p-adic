module

public import LeanPadic.Markov.Probability
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! The actual homogeneous chain with the unrescaled Definition 1.7 weights. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

namespace PadicHua

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
@[simp] theorem initialMeasure_singleton (s : ℝ) (x : ℕ) :
    initialMeasure p s {x} = ENNReal.ofReal (initialWeight p s x) := by
  simp [initialMeasure, Measure.sum_apply, Measure.smul_apply, Pi.single_apply]

omit [Fact p.Prime] in
@[simp] theorem transitionMeasure_singleton (s : ℝ) (x y : ℕ) :
    transitionMeasure p s x {y} = ENNReal.ofReal (transitionWeight p s x y) := by
  simp [transitionMeasure, Measure.sum_apply, Measure.smul_apply, Pi.single_apply]

/-- Lift the homogeneous kernel to histories by reading their last coordinate. -/
def huaHistoryKernel (s : ℝ) (n : ℕ) : Kernel (Finset.Iic n → ℕ) ℕ :=
  (huaMarkovKernel p s).comap (fun h => h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

instance huaHistoryKernel_isMarkov (s : ℝ) [Fact (-1 < s)] (n : ℕ) :
    IsMarkovKernel (huaHistoryKernel p s n) := by
  unfold huaHistoryKernel
  infer_instance

/-- The infinite trajectory measure of the prescribed initial law and kernel. -/
def huaPathMeasure (s : ℝ) [Fact (-1 < s)] : Measure (ℕ → ℕ) :=
  Kernel.trajMeasure (initialMeasure p s) (huaHistoryKernel p s)

instance huaPathMeasure_isProbabilityMeasure (s : ℝ) [Fact (-1 < s)] :
    IsProbabilityMeasure (huaPathMeasure p s) := by
  unfold huaPathMeasure
  infer_instance

/-- A path cylinder through time `n`, including time zero. -/
def pathCylinder (n : ℕ) (v : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {ω | ∀ i : ℕ, i ≤ n → ω i = v i}

@[measurability] theorem measurableSet_pathCylinder (n : ℕ) (v : ℕ → ℕ) :
    MeasurableSet (pathCylinder n v) := by
  simp only [pathCylinder, Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const))

/-- Reading a finite path prefix is exactly a singleton cylinder. -/
theorem pathCylinder_eq_preimage (n : ℕ) (v : ℕ → ℕ) :
    pathCylinder n v = Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n ⁻¹' {Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n v} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, pathCylinder, Set.mem_ofPred_eq]
  constructor
  · intro h
    funext i
    exact h i.val (Finset.mem_Iic.mp i.property)
  · intro h i hi
    exact congrFun h ⟨i, Finset.mem_Iic.mpr hi⟩

/-- The first coordinate has exactly the initial probability law. -/
theorem huaPathMeasure_initial (s : ℝ) [Fact (-1 < s)] (x : ℕ) :
    huaPathMeasure p s {ω | ω 0 = x} = ENNReal.ofReal (initialWeight p s x) := by
  have hmap : (huaPathMeasure p s).map (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) 0) =
      (initialMeasure p s).map (MeasurableEquiv.piUnique _).symm := by
    unfold huaPathMeasure Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have hset : {ω : ℕ → ℕ | ω 0 = x} =
      Preorder.frestrictLe (π := fun _ : ℕ => ℕ) 0 ⁻¹' {fun _ : Finset.Iic 0 => x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      have hi : i.val = 0 := by have := Finset.mem_Iic.mp i.property; omega
      simpa [hi] using h
    · intro h
      exact congrFun h ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  rw [hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _), hmap,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℕ)).symm ⁻¹'
      {fun _ : Finset.Iic 0 => x} = {x} := by
    ext y
    change (fun _ : Finset.Iic 0 => y) = (fun _ : Finset.Iic 0 => x) ↔ y = x
    exact ⟨fun h => congrFun h ⟨0, Finset.mem_Iic.mpr le_rfl⟩,
      fun h => by subst y; rfl⟩
  rw [hpre, initialMeasure_singleton]

/-- A finite cylinder extends by exactly one transition factor. -/
theorem huaPathMeasure_cylinder_succ (s : ℝ) [Fact (-1 < s)] (n : ℕ) (v : ℕ → ℕ) :
    huaPathMeasure p s (pathCylinder (n + 1) v) =
      huaPathMeasure p s (pathCylinder n v) *
        ENNReal.ofReal (transitionWeight p s (v n) (v (n + 1))) := by
  have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => ℕ) (μ₀ := initialMeasure p s) (κ := huaHistoryKernel p s) (a := n)
  have hset : pathCylinder (n + 1) v =
      (fun ω : ℕ → ℕ => (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n ω, ω (n + 1))) ⁻¹'
        ({Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n v} ×ˢ {v (n + 1)}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
      pathCylinder, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨funext (fun i => h i.val (by have := Finset.mem_Iic.mp i.property; omega)),
        h (n + 1) le_rfl⟩
    · rintro ⟨h, hlast⟩ i hi
      by_cases hin : i ≤ n
      · exact congrFun h ⟨i, Finset.mem_Iic.mpr hin⟩
      · have hieq : i = n + 1 := by omega
        simpa only [hieq] using hlast
  rw [hset, ← Measure.map_apply (by fun_prop) (by measurability)]
  change (Measure.map (fun ω : ℕ → ℕ =>
    (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n ω, ω (n + 1)))
      (Kernel.trajMeasure (initialMeasure p s) (huaHistoryKernel p s))) _ = _
  rw [← hmap, Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton]
  have hk : (huaHistoryKernel p s n)
      (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n v) {v (n + 1)} =
      ENNReal.ofReal (transitionWeight p s (v n) (v (n + 1))) := by
    exact transitionMeasure_singleton p s (v n) (v (n + 1))
  rw [hk]
  change ENNReal.ofReal (transitionWeight p s (v n) (v (n + 1))) *
    (Measure.map (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n) (huaPathMeasure p s))
      {Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n v} = _
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), ← pathCylinder_eq_preimage]
  exact mul_comm _ _

/-- Every finite cylinder has the genuine Markov product formula. -/
theorem huaPathMeasure_cylinder (s : ℝ) [hs : Fact (-1 < s)] (n : ℕ) (v : ℕ → ℕ) :
    huaPathMeasure p s (pathCylinder n v) = ENNReal.ofReal
      (initialWeight p s (v 0) *
        ∏ i ∈ Finset.range n, transitionWeight p s (v i) (v (i + 1))) := by
  induction n with
  | zero =>
    have hset : pathCylinder 0 v = {ω : ℕ → ℕ | ω 0 = v 0} := by
      ext ω
      simp [pathCylinder]
    simpa only [hset, Finset.range_zero, Finset.prod_empty, mul_one] using
      huaPathMeasure_initial p s (v 0)
  | succ n ih =>
    rw [huaPathMeasure_cylinder_succ, ih, Finset.prod_range_succ, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg (initialWeight_pos p hs.out _).le
        (Finset.prod_nonneg (fun i hi => transitionWeight_nonneg p hs.out _ _)))]

omit [Fact p.Prime] in
/-- A transition assigns zero mass to upward moves. -/
theorem transitionMeasure_gt_eq_zero (s : ℝ) (x : ℕ) :
    transitionMeasure p s x {y | x < y} = 0 := by
  rw [transitionMeasure, Measure.sum_apply _ ((Set.to_countable _).measurableSet)]
  apply ENNReal.tsum_eq_zero.mpr
  intro y
  by_cases hy : x < y
  · simp only [transitionWeight_eq_zero_of_lt p s hy, ENNReal.ofReal_zero,
      zero_smul, Measure.coe_zero, Pi.zero_apply]
  · simp [Measure.smul_apply, Measure.dirac_apply', hy]

/-- Each successive coordinate is at most its predecessor almost surely. -/
theorem huaPathMeasure_step_le (s : ℝ) [Fact (-1 < s)] (n : ℕ) :
    ∀ᵐ ω ∂huaPathMeasure p s, ω (n + 1) ≤ ω n := by
  rw [ae_iff]
  change huaPathMeasure p s {ω | ¬ ω (n + 1) ≤ ω n} = 0
  simp only [not_le]
  have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => ℕ) (μ₀ := initialMeasure p s) (κ := huaHistoryKernel p s) (a := n)
  let B : Set ((Finset.Iic n → ℕ) × ℕ) :=
    {z | z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩ < z.2}
  have hmB : MeasurableSet B := (Set.to_countable _).measurableSet
  have hset : {ω : ℕ → ℕ | ω n < ω (n + 1)} =
      (fun ω : ℕ → ℕ => (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n ω,
        ω (n + 1))) ⁻¹' B := rfl
  rw [hset, ← Measure.map_apply (by fun_prop) hmB]
  change (Measure.map (fun ω : ℕ → ℕ =>
    (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n ω, ω (n + 1)))
      (Kernel.trajMeasure (initialMeasure p s) (huaHistoryKernel p s))) B = 0
  rw [← hmap, Measure.compProd_apply hmB]
  change (∫⁻ h, transitionMeasure p s (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    {y | h ⟨n, Finset.mem_Iic.mpr le_rfl⟩ < y}
      ∂(Measure.map (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n) (huaPathMeasure p s))) = 0
  simp only [transitionMeasure_gt_eq_zero, lintegral_zero]

/-- The actual infinite chain is almost surely a decreasing natural sequence. -/
theorem huaPathMeasure_antitone (s : ℝ) [Fact (-1 < s)] :
    ∀ᵐ ω ∂huaPathMeasure p s, Antitone ω := by
  have hall : ∀ᵐ ω ∂huaPathMeasure p s, ∀ n : ℕ, ω (n + 1) ≤ ω n :=
    ae_all_iff.mpr (huaPathMeasure_step_le p s)
  exact hall.mono (fun ω hω => antitone_nat_of_succ_le hω)

/-- Extend any history event whose last state is fixed by a prescribed transition. -/
theorem huaPathMeasure_step_event (s : ℝ) [Fact (-1 < s)] (n x y : ℕ)
    (S : Set (Finset.Iic n → ℕ))
    (hS : ∀ h ∈ S, h ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = x) :
    huaPathMeasure p s {ω | Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n ω ∈ S ∧
      ω (n + 1) = y} =
      huaPathMeasure p s (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n ⁻¹' S) *
        ENNReal.ofReal (transitionWeight p s x y) := by
  have hSm : MeasurableSet S := (Set.to_countable _).measurableSet
  have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => ℕ) (μ₀ := initialMeasure p s) (κ := huaHistoryKernel p s) (a := n)
  have hset : {ω : ℕ → ℕ | Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n ω ∈ S ∧
      ω (n + 1) = y} =
      (fun ω : ℕ → ℕ => (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n ω, ω (n + 1))) ⁻¹'
        (S ×ˢ {y}) := rfl
  rw [hset, ← Measure.map_apply (by fun_prop) (hSm.prod (measurableSet_singleton _))]
  change (Measure.map (fun ω : ℕ → ℕ =>
    (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n ω, ω (n + 1)))
      (Kernel.trajMeasure (initialMeasure p s) (huaHistoryKernel p s))) _ = _
  rw [← hmap, Measure.compProd_apply_prod hSm (measurableSet_singleton _)]
  calc
    _ = ∫⁻ h in S, ENNReal.ofReal (transitionWeight p s x y)
        ∂(Measure.map (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) n) (huaPathMeasure p s)) := by
      apply setLIntegral_congr_fun hSm
      intro h hh
      change transitionMeasure p s (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) {y} = _
      rw [hS h hh, transitionMeasure_singleton]
    _ = _ := by
      rw [setLIntegral_const, Measure.map_apply (by fun_prop) hSm]
      exact mul_comm _ _

/-- Staying at a positive state for times `n` through `n+t`. -/
def constantBlock (n t y : ℕ) : Set (ℕ → ℕ) :=
  {ω | ∀ i : ℕ, n ≤ i → i ≤ n + t → ω i = y}

/-- Each extra constant step contributes its diagonal transition probability. -/
theorem huaPathMeasure_constantBlock_succ (s : ℝ) [Fact (-1 < s)] (n t y : ℕ) :
    huaPathMeasure p s (constantBlock n (t + 1) y) =
      huaPathMeasure p s (constantBlock n t y) *
        ENNReal.ofReal (transitionWeight p s y y) := by
  let S : Set (Finset.Iic (n + t) → ℕ) :=
    {h | ∀ i : Finset.Iic (n + t), n ≤ i.val → h i = y}
  have hS : ∀ h ∈ S, h ⟨n + t, Finset.mem_Iic.mpr le_rfl⟩ = y :=
    fun h hh => hh ⟨n + t, Finset.mem_Iic.mpr le_rfl⟩ (Nat.le_add_right n t)
  have hpre : Preorder.frestrictLe (π := fun _ : ℕ => ℕ) (n + t) ⁻¹' S =
      constantBlock n t y := by
    ext ω
    constructor
    · intro h i hni hit
      exact h ⟨i, Finset.mem_Iic.mpr hit⟩ hni
    · intro h i hni
      exact h i.val hni (Finset.mem_Iic.mp i.property)
  have hext : {ω : ℕ → ℕ |
      Preorder.frestrictLe (π := fun _ : ℕ => ℕ) (n + t) ω ∈ S ∧ ω (n + t + 1) = y} =
      constantBlock n (t + 1) y := by
    ext ω
    constructor
    · rintro ⟨h, hlast⟩ i hni hi
      by_cases hit : i ≤ n + t
      · exact h ⟨i, Finset.mem_Iic.mpr hit⟩ hni
      · have hieq : i = n + t + 1 := by omega
        simpa only [hieq] using hlast
    · intro h
      exact ⟨fun i hni => h i.val hni (by have := Finset.mem_Iic.mp i.property; omega),
        h (n + t + 1) (by omega) (by omega)⟩
  simpa only [hpre, hext] using huaPathMeasure_step_event p s (n + t) y y S hS

/-- A constant block has probability at most the corresponding diagonal power. -/
theorem huaPathMeasure_constantBlock_le (s : ℝ) [Fact (-1 < s)] (n t y : ℕ) :
    huaPathMeasure p s (constantBlock n t y) ≤
      ENNReal.ofReal (transitionWeight p s y y) ^ t := by
  induction t with
  | zero => simpa only [pow_zero] using prob_le_one (μ := huaPathMeasure p s)
  | succ t ih =>
    rw [huaPathMeasure_constantBlock_succ, pow_succ]
    exact mul_le_mul ih le_rfl bot_le bot_le

/-- The probability of a self-loop is the bare quadratic factor. -/
theorem transitionWeight_self {s : ℝ} (hs : -1 < s) (x : ℕ) :
    transitionWeight p s x x = (p : ℝ) ^ (-(x : ℝ) ^ 2 - s * x) := by
  simp only [transitionWeight, le_refl, reduceIte, Nat.sub_self, qPochhammer_zero, mul_one]
  field_simp [ne_of_gt (q_pochhammer_pos p x), ne_of_gt (a_pochhammer_pos p hs x)]

/-- Every positive state has strictly subunit self-loop probability. -/
theorem transitionWeight_self_lt_one {s : ℝ} (hs : -1 < s) {x : ℕ} (hx : 0 < x) :
    transitionWeight p s x x < 1 := by
  rw [transitionWeight_self p hs]
  apply Real.rpow_lt_one_of_one_lt_of_neg (prime_real_one_lt p)
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hprod : 0 < (x : ℝ) * ((x : ℝ) + s) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- A trajectory cannot remain forever at a fixed positive state. -/
theorem huaPathMeasure_constant_tail_zero (s : ℝ) [hs : Fact (-1 < s)]
    (n y : ℕ) (hy : 0 < y) :
    huaPathMeasure p s {ω | ∀ i : ℕ, n ≤ i → ω i = y} = 0 := by
  have hr : ENNReal.ofReal (transitionWeight p s y y) < 1 :=
    ENNReal.ofReal_lt_one.mpr (transitionWeight_self_lt_one p hs.out hy)
  have hb (t : ℕ) : huaPathMeasure p s {ω | ∀ i : ℕ, n ≤ i → ω i = y} ≤
      ENNReal.ofReal (transitionWeight p s y y) ^ t := by
    apply le_trans (measure_mono (show {ω : ℕ → ℕ | ∀ i : ℕ, n ≤ i → ω i = y} ⊆
      constantBlock n t y from fun ω hω i hni hi => hω i hni))
    exact huaPathMeasure_constantBlock_le p s n t y
  have hle : huaPathMeasure p s {ω | ∀ i : ℕ, n ≤ i → ω i = y} ≤ 0 :=
    ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (Filter.Eventually.of_forall hb)
  exact le_antisymm hle bot_le

private theorem antitone_nat_eventually_constant (ω : ℕ → ℕ) (hω : Antitone ω) :
    ∃ n y : ℕ, ∀ i : ℕ, n ≤ i → ω i = y := by
  have hex : ∃ y : ℕ, ∃ n : ℕ, ω n = y := ⟨ω 0, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hex
  refine ⟨n, Nat.find hex, fun i hi => ?_⟩
  exact le_antisymm ((hω hi).trans_eq hn) (Nat.find_min' hex ⟨i, rfl⟩)

/-- Almost every actual trajectory is eventually absorbed at zero. -/
theorem huaPathMeasure_eventually_zero (s : ℝ) [hs : Fact (-1 < s)] :
    ∀ᵐ ω ∂huaPathMeasure p s, ∃ M : ℕ, ∀ i : ℕ, M ≤ i → ω i = 0 := by
  have hnot (n y : ℕ) : ∀ᵐ ω ∂huaPathMeasure p s,
      y ≠ 0 → ¬ (∀ i : ℕ, n ≤ i → ω i = y) := by
    by_cases hy : y = 0
    · simp only [hy, ne_eq, not_true_eq_false, false_implies, Filter.eventually_true]
    · rw [ae_iff]
      simpa [hy] using
        huaPathMeasure_constant_tail_zero p s n y (Nat.pos_of_ne_zero hy)
  have hall : ∀ᵐ ω ∂huaPathMeasure p s, ∀ n y : ℕ,
      y ≠ 0 → ¬ (∀ i : ℕ, n ≤ i → ω i = y) :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (hnot n))
  filter_upwards [huaPathMeasure_antitone p s, hall] with ω hanti hnon
  obtain ⟨n, y, htail⟩ := antitone_nat_eventually_constant ω hanti
  have hy : y = 0 := by
    by_contra hyn
    exact hnon n y hyn htail
  exact ⟨n, fun i hi => (htail i hi).trans hy⟩

/-- The chain is almost surely an element of the padded partition space. -/
theorem huaPathMeasure_partition_support (s : ℝ) [Fact (-1 < s)] :
    ∀ᵐ ω ∂huaPathMeasure p s, Antitone ω ∧ ∃ M, ∀ i, M ≤ i → ω i = 0 :=
  (huaPathMeasure_antitone p s).and (huaPathMeasure_eventually_zero p s)

end PadicHua
