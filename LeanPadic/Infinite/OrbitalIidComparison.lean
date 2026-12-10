module

public import LeanPadic.Infinite.GLFrameLaw
public import LeanPadic.Infinite.OrbitalIidComparisonTransforms
public import LeanPadic.Infinite.PartitionOrbitalLimitPrefix
public import LeanPadic.Infinite.OrbitalMixtureProjection

/-! Uniform comparison between actual finite orbital corners and independent-entry models. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal
namespace PadicHua

/-- Independent products add two uniform event errors. -/
theorem uniform_event_error_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (μ' ν' : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] (ε δ : ℝ≥0∞)
    (h₁ : ∀ A, MeasurableSet A → μ A ≤ ν A + ε ∧ ν A ≤ μ A + ε)
    (h₂ : ∀ A, MeasurableSet A → μ' A ≤ ν' A + δ ∧ ν' A ≤ μ' A + δ)
    (A : Set (X × Y)) (hA : MeasurableSet A) :
    (μ.prod μ') A ≤ (ν.prod ν') A + (ε + δ) ∧
      (ν.prod ν') A ≤ (μ.prod μ') A + (ε + δ) := by
  have hstep {M M' : Measure X} [IsProbabilityMeasure M] [IsProbabilityMeasure M']
      {R : Measure Y} [IsProbabilityMeasure R] {e : ℝ≥0∞}
      (h : ∀ S, MeasurableSet S → M S ≤ M' S + e) :
      (M.prod R) A ≤ (M'.prod R) A + e := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    calc
      _ ≤ ∫⁻ y, M' ((fun x => (x, y)) ⁻¹' A) + e ∂R :=
        lintegral_mono (fun y => h _ (hA.preimage (measurable_id.prodMk measurable_const)))
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
  have hstep' {M M' : Measure Y} [IsProbabilityMeasure M] [IsProbabilityMeasure M']
      {R : Measure X} [IsProbabilityMeasure R] {e : ℝ≥0∞}
      (h : ∀ S, MeasurableSet S → M S ≤ M' S + e) :
      (R.prod M) A ≤ (R.prod M') A + e := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    calc
      _ ≤ ∫⁻ x, M' (Prod.mk x ⁻¹' A) + e ∂R :=
        lintegral_mono (fun x => h _ (hA.preimage (measurable_const.prodMk measurable_id)))
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
  constructor
  · calc
      _ ≤ (ν.prod μ') A + ε := hstep (fun S hS => (h₁ S hS).1)
      _ ≤ ((ν.prod ν') A + δ) + ε := add_le_add (hstep' (fun S hS => (h₂ S hS).1)) le_rfl
      _ = _ := by ac_rfl

  · calc
      _ ≤ (μ.prod ν') A + ε := hstep (fun S hS => (h₁ S hS).2)
      _ ≤ ((μ.prod μ') A + δ) + ε := add_le_add (hstep' (fun S hS => (h₂ S hS).2)) le_rfl
      _ = _ := by ac_rfl

theorem uniform_event_error_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (ε : ℝ≥0∞)
    (herr : ∀ A, MeasurableSet A → μ A ≤ ν A + ε ∧ ν A ≤ μ A + ε)
    (f : X → Y) (hf : Measurable f) (A : Set Y) (hA : MeasurableSet A) :
    μ.map f A ≤ ν.map f A + ε ∧ ν.map f A ≤ μ.map f A + ε := by
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact herr _ (hA.preimage hf)

variable (p : ℕ) [Fact p.Prime]

/-- The literal weighted finite rank-one polynomial on independent rectangular arrays. -/
def weightedFrameCorner {N : ℕ} (k : DeltaN N) (L : ℕ)
    (XY : (Fin L → Fin N → ℤ_[p]) × (Fin N → Fin L → ℤ_[p])) : FinMat p L :=
  fun i j => ∑ t : Fin N, diagEntry p (k.val t) * (XY.1 i t : ℚ_[p]) * (XY.2 t j : ℚ_[p])

theorem measurable_weightedFrameCorner {N : ℕ} (k : DeltaN N) (L : ℕ) :
    Measurable (weightedFrameCorner p k L) := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold weightedFrameCorner
  fun_prop

theorem finiteIidSpectrumCornerLaw_eq_product_map {N : ℕ} (k : DeltaN N) (L : ℕ) :
    finiteIidSpectrumCornerLaw p k L =
      ((rankOneRectangleHaar p L N).prod (rankOneRectangleHaar p N L)).map
        (weightedFrameCorner p k L) := by
  rw [← noiseLaw_map_rankOneXYProjection p L L N,
    Measure.map_map (measurable_weightedFrameCorner p k L) (by fun_prop [rankOneXProjection, rankOneYProjection])]
  rfl

def compactGLFirstInvColumns {L N : ℕ} (hLN : L ≤ N) (C : IntegralGL p N) :
    Fin N → Fin L → ℤ_[p] := fun i j => C⁻¹.val i (Fin.castLE hLN j)

theorem measurable_compactGLFirstInvColumns {L N : ℕ} (hLN : L ≤ N) :
    Measurable (compactGLFirstInvColumns p hLN) := by
  have ht : Measurable (fun A : Fin L → Fin N → ℤ_[p] => fun i j => A j i) := by fun_prop
  exact ht.comp ((continuous_compactGLFirstRows p hLN).measurable.comp
    (continuous_orbitalIntegralGLInvTranspose p N).measurable)

theorem compactGLHaar_map_firstInvColumns {L N : ℕ} (hLN : L ≤ N) :
    (compactGLHaar p N).map (compactGLFirstInvColumns p hLN) =
      ((compactGLHaar p N).map (compactGLFirstRows p hLN)).map
        (fun A : Fin L → Fin N → ℤ_[p] => fun i j => A j i) := by
  have ht : Measurable (fun A : Fin L → Fin N → ℤ_[p] => fun i j => A j i) := by fun_prop
  rw [show compactGLFirstInvColumns p hLN =
      (fun A : Fin L → Fin N → ℤ_[p] => fun i j => A j i) ∘
      (compactGLFirstRows p hLN) ∘ (orbitalIntegralGLInvTranspose p N) by rfl]
  rw [← Measure.map_map ht ((continuous_compactGLFirstRows p hLN).measurable.comp
      (continuous_orbitalIntegralGLInvTranspose p N).measurable),
    ← Measure.map_map (continuous_compactGLFirstRows p hLN).measurable
      (continuous_orbitalIntegralGLInvTranspose p N).measurable,
    compactGLHaar_map_orbitalIntegralGLInvTranspose]

theorem projectedFiniteOrbitalMeasure_eq_frame_product_map {L N : ℕ} (hLN : L ≤ N)
    (k : DeltaN N) :
    projectedFiniteOrbitalMeasure p L k =
      (((compactGLHaar p N).map (compactGLFirstRows p hLN)).prod
        ((compactGLHaar p N).map (compactGLFirstInvColumns p hLN))).map
          (weightedFrameCorner p k L) := by
  rw [Measure.map_prod_map _ _ (continuous_compactGLFirstRows p hLN).measurable
      (measurable_compactGLFirstInvColumns p hLN),
    Measure.map_map (measurable_weightedFrameCorner p k L)
      ((continuous_compactGLFirstRows p hLN).measurable.prodMap
        (measurable_compactGLFirstInvColumns p hLN))]
  unfold projectedFiniteOrbitalMeasure finiteOrbitalMeasure finiteOrbitAverage
  rw [Measure.map_map (continuous_finiteMatrixCorner p L N).measurable
    (continuous_finiteAction_bases p (Matrix.diagonal (fun t => diagEntry p (k.val t)))).measurable]
  congr 1
  funext BC
  rw [Function.comp_apply, finiteMatrixCorner_eq_submatrix p hLN]
  funext i j
  simp [finiteAction, Matrix.mul_apply, Matrix.diagonal, weightedFrameCorner,
    compactGLFirstRows, compactGLFirstInvColumns, rationalMatrix, mul_comm, mul_assoc]

/-- Uniformly in the entire finite spectrum, actual orbital corners approach their
independent-entry finite model in the uniform measurable-event metric. -/
theorem projectedFiniteOrbitalMeasure_iid_uniform_event_limit (L : ℕ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : DeltaN N, ∀ A : Set (FinMat p L), MeasurableSet A →
      projectedFiniteOrbitalMeasure p L k A ≤ finiteIidSpectrumCornerLaw p k L A + ε ∧
      finiteIidSpectrumCornerLaw p k L A ≤ projectedFiniteOrbitalMeasure p L k A + ε := by
  have hh := compactGLHaar_firstRows_uniform_event_limit p L (ENNReal.half_pos hε.ne')
  filter_upwards [hh, eventually_ge_atTop L] with N hN hLN k A hA
  let μ := (compactGLHaar p N).map (compactGLFirstRows p hLN)
  let μ' := (compactGLHaar p N).map (compactGLFirstInvColumns p hLN)
  have hrow : ∀ S, MeasurableSet S → μ S ≤ rankOneRectangleHaar p L N S + ε / 2 ∧
      rankOneRectangleHaar p L N S ≤ μ S + ε / 2 := hN hLN
  have hcol : ∀ S, MeasurableSet S → μ' S ≤ rankOneRectangleHaar p N L S + ε / 2 ∧
      rankOneRectangleHaar p N L S ≤ μ' S + ε / 2 := by
    intro S hS
    have ht : Measurable (fun X : Fin L → Fin N → ℤ_[p] => fun i j => X j i) := by fun_prop
    have h := uniform_event_error_map μ (rankOneRectangleHaar p L N) (ε / 2) hrow _ ht S hS
    change _ ≤ _ + ε / 2 ∧ _ ≤ _ + ε / 2
    simpa only [μ, μ', compactGLHaar_map_firstInvColumns, rowFrameHaar_map_transpose] using h
  have hp := uniform_event_error_prod μ (rankOneRectangleHaar p L N)
    μ' (rankOneRectangleHaar p N L) (ε / 2) (ε / 2) hrow hcol
  have h := uniform_event_error_map (μ.prod μ')
    ((rankOneRectangleHaar p L N).prod (rankOneRectangleHaar p N L)) (ε / 2 + ε / 2)
    hp (weightedFrameCorner p k L) (measurable_weightedFrameCorner p k L) A hA
  simpa only [μ, μ', ← projectedFiniteOrbitalMeasure_eq_frame_product_map p hLN,
    ← finiteIidSpectrumCornerLaw_eq_product_map, ENNReal.add_halves] using h

end PadicHua
