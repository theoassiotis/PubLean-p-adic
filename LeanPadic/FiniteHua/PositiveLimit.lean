module

public import LeanPadic.FiniteHua.ColumnLaw
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Pointwise convergence of the literal finite positive-column law,
Lemma 3.7 of arXiv:2009.04762v2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory
open scoped BigOperators Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The exact finite positive initial weights converge to Definition 1.7. -/
theorem tendsto_finitePositiveInitialWeight {s : ℝ} (hs : -1 < s) (y : ℕ) :
    Tendsto (fun N : ℕ => finitePositiveInitialWeight p s N y) atTop
      (𝓝 (initialWeight p s y)) := by
  have hQ := qPochhammer_tendsto (q_pos p).le (q_lt_one p) (q_pos p).le (q_lt_one p)
  have hA := qPochhammer_tendsto (a_pos p s).le (a_lt_one p hs)
    (q_pos p).le (q_lt_one p)
  have hQinf : qPochhammerInf (q p) (q p) ≠ 0 :=
    ne_of_gt (qPochhammerInf_pos (q_pos p).le (q_lt_one p) (q_pos p).le (q_lt_one p))
  have hAinf : qPochhammerInf (a p s) (q p) ≠ 0 :=
    ne_of_gt (hua_pochhammer_converges_positive p hs).2
  have hdouble : Tendsto (fun N : ℕ => 2 * N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b, fun n hn => by omega⟩
  have hC : Tendsto (fun N : ℕ => huaConstant p s N) atTop
      (𝓝 (qPochhammerInf (a p s) (q p) ^ 2 / qPochhammerInf (a p s) (q p))) :=
    (hA.pow 2).div (hA.comp hdouble) hAinf
  have hden : qPochhammer (q p) (q p) y * qPochhammerInf (q p) (q p) ^ 2 *
      qPochhammer (a p s) (q p) y ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (ne_of_gt (q_pochhammer_pos p y))
      (pow_ne_zero 2 hQinf)) (ne_of_gt (a_pochhammer_pos p hs y))
  have hlim := (hC.mul (hQ.pow 2)).mul
    ((show Tendsto (fun _ : ℕ => (p : ℝ) ^ (-(y : ℝ) ^ 2 - s * y)) atTop
        (𝓝 ((p : ℝ) ^ (-(y : ℝ) ^ 2 - s * y))) from tendsto_const_nhds).div
      ((tendsto_const_nhds.mul ((hQ.comp (tendsto_sub_atTop_nat y)).pow 2)).mul
        tendsto_const_nhds) hden)
  have hevent : (fun N : ℕ =>
      (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
        ((p : ℝ) ^ (-(y : ℝ) ^ 2 - s * y) /
          (qPochhammer (q p) (q p) y * qPochhammer (q p) (q p) (N - y) ^ 2 *
            qPochhammer (a p s) (q p) y))) =ᶠ[atTop]
      (fun N => finitePositiveInitialWeight p s N y) := by
    filter_upwards [eventually_ge_atTop y] with N hN
    simp only [finitePositiveInitialWeight, hN, reduceIte]
  have hvalue :
      (qPochhammerInf (a p s) (q p) ^ 2 / qPochhammerInf (a p s) (q p) *
        qPochhammerInf (q p) (q p) ^ 2) *
        ((p : ℝ) ^ (-(y : ℝ) ^ 2 - s * y) /
          (qPochhammer (q p) (q p) y * qPochhammerInf (q p) (q p) ^ 2 *
            qPochhammer (a p s) (q p) y)) = initialWeight p s y := by
    unfold initialWeight
    field_simp [hAinf, hQinf]
  rw [hvalue] at hlim
  exact hlim.congr' hevent

/-- Finite positive-column masses converge on every finite initial interval. -/
theorem tendsto_finitePositiveInitialWeight_sum_range {s : ℝ} (hs : -1 < s) (K : ℕ) :
    Tendsto (fun N : ℕ => ∑ y ∈ Finset.range K, finitePositiveInitialWeight p s N y)
      atTop (𝓝 (∑ y ∈ Finset.range K, initialWeight p s y)) := by
  exact tendsto_finsetSum (Finset.range K)
    (fun y _ => tendsto_finitePositiveInitialWeight p hs y)

/-- The literal finite initial laws are uniformly tight on the natural numbers. -/
theorem finitePositiveInitialWeight_tight {s : ℝ} (hs : -1 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N : ℕ,
      1 - ε < ∑ y ∈ Finset.range K, finitePositiveInitialWeight p s N y := by
  have hpartial := (initialWeight_summable p hs).tendsto_sum_tsum_nat
  rw [initialWeight_tsum p hs] at hpartial
  obtain ⟨K, hK⟩ := (hpartial.eventually_const_lt (by linarith : 1 - ε < 1)).exists
  have hevent := (tendsto_finitePositiveInitialWeight_sum_range p hs K).eventually_const_lt hK
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hevent
  refine ⟨max K (N₀ + 1), fun N => ?_⟩
  by_cases hN : N₀ ≤ N
  · apply (hN₀ N hN).trans_le
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_max_left _ _))
    intro y hy hyK
    exact finitePositiveInitialWeight_nonneg p hs N y
  · have hfull : (∑ y ∈ Finset.range (max K (N₀ + 1)),
        finitePositiveInitialWeight p s N y) = 1 := by
      rw [← finitePositiveInitialWeight_tsum p hs N]
      symm
      apply tsum_eq_sum
      intro y hy
      have hyK : ¬y < max K (N₀ + 1) := by simpa only [Finset.mem_range] using hy
      have hny : ¬y ≤ N := by omega
      simp only [finitePositiveInitialWeight, hny, reduceIte]
    rw [hfull]
    linarith

/-- Actual finite Hua positive-column atoms converge to the prescribed initial law. -/
theorem tendsto_finiteHua_firstPositiveColumn {s : ℝ} (hs : -1 < s) (y : ℕ) :
    Tendsto (fun N : ℕ => finiteHua p s N
      {Z | spectrumTailCount (singularNumbers p N Z) 0 = y}) atTop
      (𝓝 (ENNReal.ofReal (initialWeight p s y))) := by
  simp_rw [finiteHua_firstPositiveColumn p hs]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_finitePositiveInitialWeight p hs y)

/-- Lemma 3.7 as genuine convergence in distribution of probability measures. -/
theorem tendsto_finitePositiveInitialMeasure (s : ℝ) [hs : Fact (-1 < s)] :
    Tendsto (fun N : ℕ => (finitePositiveInitialMeasure p s N).toProbabilityMeasure)
      atTop (𝓝 (initialMeasure p s).toProbabilityMeasure) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  change initialMeasure p s G ≤
    liminf (fun N : ℕ => finitePositiveInitialMeasure p s N G) atTop
  have hinit : initialMeasure p s G = ∑' y : ℕ,
      if y ∈ G then ENNReal.ofReal (initialWeight p s y) else 0 := by
    simp [initialMeasure, Measure.sum_apply _ hG.measurableSet, Measure.smul_apply,
      Measure.dirac_apply' _ hG.measurableSet, Set.indicator_apply, mul_ite]
  rw [hinit, ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro K
  have hfinite : Tendsto (fun N : ℕ => ∑ y ∈ Finset.range K,
      if y ∈ G then ENNReal.ofReal (finitePositiveInitialWeight p s N y) else 0)
      atTop (𝓝 (∑ y ∈ Finset.range K,
        if y ∈ G then ENNReal.ofReal (initialWeight p s y) else 0)) := by
    apply tendsto_finsetSum
    intro y hy
    by_cases hmem : y ∈ G
    · simp only [hmem, reduceIte]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_finitePositiveInitialWeight p hs.out y)
    · simp only [hmem, reduceIte]
      exact tendsto_const_nhds
  rw [← hfinite.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall (fun N => ?_)) ?_ ?_
  · calc
      _ ≤ ∑' y : ℕ, if y ∈ G then
          ENNReal.ofReal (finitePositiveInitialWeight p s N y) else 0 := ENNReal.sum_le_tsum _
      _ = finitePositiveInitialMeasure p s N G := by
        simp [finitePositiveInitialMeasure, Measure.sum_apply _ hG.measurableSet,
          Measure.smul_apply, Measure.dirac_apply' _ hG.measurableSet, Set.indicator_apply, mul_ite]
  · exact ⟨0, Eventually.of_forall (fun _ => bot_le)⟩
  · exact isCoboundedUnder_ge_of_le atTop (fun _ => le_top)

/-- Every fixed actual finite Hua positive-column history converges to the
corresponding history of the Definition 1.7 Markov chain. -/
theorem tendsto_finiteHua_positiveColumn_cylinder {s : ℝ} (hs : -1 < s) (n : ℕ)
    (x : Fin (n + 1) → ℕ) :
    Tendsto (fun N : ℕ => finiteHua p s N {Z | ∀ i : Fin (n + 1),
      spectrumTailCount (singularNumbers p N Z) (i.val : ℤ) = x i}) atTop
      (𝓝 (ENNReal.ofReal (initialWeight p s (x 0) *
        ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)))) := by
  simp_rw [finiteHua_positiveColumn_cylinder p hs]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_finitePositiveInitialWeight p hs (x 0)).mul tendsto_const_nhds)

/-- Uniform tightness for the actual positive singular-column counts under finite Hua. -/
theorem finiteHua_firstPositiveColumn_tight {s : ℝ} (hs : -1 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N : ℕ, ENNReal.ofReal (1 - ε) ≤
      finiteHua p s N {Z | spectrumTailCount (singularNumbers p N Z) 0 < K} := by
  obtain ⟨K, hK⟩ := finitePositiveInitialWeight_tight p hs hε
  refine ⟨K, fun N => ?_⟩
  have hm : Measurable (fun Z : FinMat p N =>
      spectrumTailCount (singularNumbers p N Z) 0) :=
    (measurable_of_countable (fun k : DeltaN N => spectrumTailCount k 0)).comp
      (measurable_singularNumbers p N)
  change ENNReal.ofReal (1 - ε) ≤ finiteHua p s N
    ((fun Z => spectrumTailCount (singularNumbers p N Z) 0) ⁻¹' Set.Iio K)
  rw [← Measure.map_apply hm measurableSet_Iio, finiteHua_map_firstPositiveColumn p hs N,
    finitePositiveInitialMeasure_Iio p hs N K]
  exact ENNReal.ofReal_le_ofReal (hK N).le

end PadicHua
