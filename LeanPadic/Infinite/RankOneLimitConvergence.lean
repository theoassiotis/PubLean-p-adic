module

public import LeanPadic.Infinite.RankOneLimit
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The failure probability in the rectangular rank-one Haar bound tends to zero.
Consequently the actual finite rank-one laws approach Haar uniformly over events. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Read the first r summand rows and n spatial columns from the Y noise. -/
def rankOneYProjection (n r : ℕ) (ω : Noise p) : Fin r → Fin n → ℤ_[p] :=
  fun t j => ω (1, t.val, j.val)

theorem noiseLaw_map_rankOneYProjection (n r : ℕ) :
    (noiseLaw p).map (rankOneYProjection p n r) = rankOneRectangleHaar p r n := by
  let f : Fin r × Fin n → NoiseIndex := fun z => (1, z.1.val, z.2.val)
  have hf : Function.Injective f := by
    intro a b hab
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun z : NoiseIndex => z.2.1) hab
    · apply Fin.ext
      exact congrArg (fun z : NoiseIndex => z.2.2) hab
  have hflat := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : NoiseIndex => integerHaar p) hf
  calc
    _ = ((noiseLaw p).map (fun ω z => ω (f z))).map
        (MeasurableEquiv.curry (Fin r) (Fin n) ℤ_[p]) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [noiseLaw, hflat, Measure.infinitePi_map_curry
        (fun _ : Fin r => fun _ : Fin n => integerHaar p)]
      simp only [Measure.infinitePi_eq_pi, rankOneRectangleHaar]

/-- Swap the two natural indices in every noise mode. -/
def rankOneAxesSwap : Noise p ≃+ Noise p where
  toFun := fun ω t => ω (t.1, t.2.2, t.2.1)
  invFun := fun ω t => ω (t.1, t.2.2, t.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl

theorem noiseLaw_measurePreserving_rankOneAxesSwap :
    MeasurePreserving (rankOneAxesSwap p) (noiseLaw p) (noiseLaw p) :=
  noiseLaw_measurePreserving_addEquiv p (rankOneAxesSwap p)
    (by exact continuous_pi (fun _ => continuous_apply _))
    (by exact continuous_pi (fun _ => continuous_apply _))

/-- For almost every Y realization, all sufficiently large summand counts have a unit frame. -/
theorem ae_eventually_rankOneUnitFrame (n : ℕ) :
    ∀ᵐ ω ∂noiseLaw p, ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r →
      rankOneYProjection p n r ω ∈ rankOneUnitFrame p n r := by
  have hh := (noiseLaw_measurePreserving_rankOneAxesSwap p).quasiMeasurePreserving.ae
    (ae_eventually_unit_Y_frame p n)
  filter_upwards [hh] with ω hω
  obtain ⟨r0, hr0⟩ := hω
  refine ⟨r0, fun r hr => ?_⟩
  obtain ⟨f, hf⟩ := hr0 r hr
  exact ⟨f, hf⟩

/-- The probability that the Y array has no integral unit row minor tends to zero. -/
theorem tendsto_rankOne_badFrame (n : ℕ) :
    Tendsto (fun r : ℕ => rankOneRectangleHaar p r n (rankOneUnitFrame p n r)ᶜ)
      atTop (𝓝 0) := by
  let F : ℕ → Noise p → ℝ≥0∞ := fun r =>
    ((rankOneYProjection p n r) ⁻¹' (rankOneUnitFrame p n r)ᶜ).indicator (fun _ => 1)
  have hmeas (r : ℕ) : MeasurableSet ((rankOneYProjection p n r) ⁻¹'
      (rankOneUnitFrame p n r)ᶜ) :=
    (measurableSet_rankOneUnitFrame p n r).compl.preimage (by fun_prop [rankOneYProjection])
  have hlim : ∀ᵐ ω ∂noiseLaw p, Tendsto (fun r => F r ω) atTop (𝓝 0) := by
    filter_upwards [ae_eventually_rankOneUnitFrame p n] with ω hω
    obtain ⟨r0, hr0⟩ := hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop r0] with r hr
    simp only [F, Set.indicator_of_notMem (show ω ∉ (rankOneYProjection p n r) ⁻¹'
      (rankOneUnitFrame p n r)ᶜ from by simpa only [Set.mem_preimage, Set.mem_compl_iff, not_not] using hr0 r hr)]
  have h := tendsto_lintegral_of_dominated_convergence (μ := noiseLaw p)
    (fun _ => (1 : ℝ≥0∞)) (fun r => measurable_const.indicator (hmeas r))
    (fun r => ae_of_all _ (Set.indicator_le_self
      ((rankOneYProjection p n r) ⁻¹' (rankOneUnitFrame p n r)ᶜ) (fun _ => (1 : ℝ≥0∞))))
    (by simp) hlim
  have heq (r : ℕ) : (∫⁻ ω, F r ω ∂noiseLaw p) =
      rankOneRectangleHaar p r n (rankOneUnitFrame p n r)ᶜ := by
    rw [show (∫⁻ ω, F r ω ∂noiseLaw p) =
        noiseLaw p ((rankOneYProjection p n r) ⁻¹' (rankOneUnitFrame p n r)ᶜ) by exact (lintegral_indicator_const (hmeas r) 1).trans (one_mul _)]
    rw [← noiseLaw_map_rankOneYProjection p n r,
      Measure.map_apply (by fun_prop [rankOneYProjection]) (measurableSet_rankOneUnitFrame p n r).compl]
  change Tendsto (fun r => ∫⁻ ω, F r ω ∂noiseLaw p) atTop (𝓝 (∫⁻ _ω : Noise p, 0 ∂noiseLaw p)) at h
  simpa only [heq, lintegral_zero] using h

/-- The actual finite rectangular rank-one law approaches product Haar uniformly over all
measurable events, in the additive event-error formulation of total variation. -/
theorem rankOneRectangleLaw_uniform_event_limit (m n : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ A : Set (Fin m → Fin n → ℤ_[p]), MeasurableSet A →
      rankOneRectangleLaw p m n r A ≤ rankOneRectangleHaar p m n A + ε ∧
      rankOneRectangleHaar p m n A ≤ rankOneRectangleLaw p m n r A + ε := by
  have hh := (tendsto_rankOne_badFrame p n).eventually (Iio_mem_nhds hε)
  filter_upwards [hh] with r hr A hA
  obtain ⟨hu, hl⟩ := rankOneRectangleLaw_event_bound p m n r A hA
  exact ⟨hu.trans (add_le_add le_rfl hr.le), hl.trans (add_le_add le_rfl hr.le)⟩

end PadicHua
