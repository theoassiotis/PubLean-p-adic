module

public import LeanPadic.Infinite.RankOneLimitConvergence
public import Mathlib.MeasureTheory.Group.Convolution

/-! Independent integral noise preserves uniform event convergence to product Haar. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace PadicHua

/-- A right invariant measure absorbs independent probability noise under addition. -/
theorem addHaar_absorbs_probability {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] (H ρ : Measure G) [SFinite H] [IsProbabilityMeasure ρ]
    [H.IsAddRightInvariant] :
    (H.prod ρ).map (fun xy : G × G => xy.1 + xy.2) = H := by
  ext A hA
  rw [Measure.map_apply measurable_add hA, Measure.prod_apply_symm (hA.preimage measurable_add)]
  have heq (y : G) : H ((fun x => (x, y)) ⁻¹'
      ((fun xy : G × G => xy.1 + xy.2) ⁻¹' A)) = H A :=
    measure_preimage_add_right H y A
  simp only [heq]
  simp

/-- Uniform two-sided event error is preserved by convolution with arbitrary independent
probability noise when the target is translation invariant. -/
theorem uniform_event_error_add_independent {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] (μ H ρ : Measure G) [SFinite μ] [IsProbabilityMeasure ρ]
    [H.IsAddRightInvariant] (ε : ℝ≥0∞)
    (herr : ∀ A : Set G, MeasurableSet A → μ A ≤ H A + ε ∧ H A ≤ μ A + ε)
    (A : Set G) (hA : MeasurableSet A) :
    ((μ.prod ρ).map (fun xy : G × G => xy.1 + xy.2)) A ≤ H A + ε ∧
      H A ≤ ((μ.prod ρ).map (fun xy : G × G => xy.1 + xy.2)) A + ε := by
  let g : G → ℝ≥0∞ := fun y => μ ((fun x => x + y) ⁻¹' A)
  have hprod : ((μ.prod ρ).map (fun xy : G × G => xy.1 + xy.2)) A = ∫⁻ y, g y ∂ρ := by
    rw [Measure.map_apply measurable_add hA, Measure.prod_apply_symm (hA.preimage measurable_add)]
    rfl
  have hpoint (y : G) : g y ≤ H A + ε ∧ H A ≤ g y + ε := by
    have h := herr ((fun x => x + y) ⁻¹' A) (hA.preimage (by fun_prop))
    rwa [measure_preimage_add_right H y A] at h
  rw [hprod]
  constructor
  · calc
      _ ≤ ∫⁻ _y : G, H A + ε ∂ρ := lintegral_mono (fun y => (hpoint y).1)
      _ = _ := by simp
  · calc
      H A = ∫⁻ _y : G, H A ∂ρ := by simp
      _ ≤ ∫⁻ y, g y + ε ∂ρ := lintegral_mono (fun y => (hpoint y).2)
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp

variable (p : ℕ) [Fact p.Prime]

/-- Product integral Haar absorbs any independent integral rectangular noise. -/
theorem rankOneRectangleHaar_absorbs_probability (m n : ℕ)
    (ρ : Measure (Fin m → Fin n → ℤ_[p])) [IsProbabilityMeasure ρ] :
    ((rankOneRectangleHaar p m n).prod ρ).map
      (fun xy : (Fin m → Fin n → ℤ_[p]) × (Fin m → Fin n → ℤ_[p]) => xy.1 + xy.2) =
      rankOneRectangleHaar p m n :=
  addHaar_absorbs_probability _ ρ

/-- The original rank-one error bound is uniform over every independent probability noise law. -/
theorem rankOneRectangleLaw_add_independent_event_bound (m n r : ℕ)
    (ρ : Measure (Fin m → Fin n → ℤ_[p])) [IsProbabilityMeasure ρ]
    (A : Set (Fin m → Fin n → ℤ_[p])) (hA : MeasurableSet A) :
    (((rankOneRectangleLaw p m n r).prod ρ).map
      (fun xy : (Fin m → Fin n → ℤ_[p]) × (Fin m → Fin n → ℤ_[p]) => xy.1 + xy.2)) A ≤
        rankOneRectangleHaar p m n A + rankOneRectangleHaar p r n (rankOneUnitFrame p n r)ᶜ ∧
      rankOneRectangleHaar p m n A ≤
        (((rankOneRectangleLaw p m n r).prod ρ).map
          (fun xy : (Fin m → Fin n → ℤ_[p]) × (Fin m → Fin n → ℤ_[p]) => xy.1 + xy.2)) A +
        rankOneRectangleHaar p r n (rankOneUnitFrame p n r)ᶜ := by
  have : SFinite (rankOneRectangleLaw p m n r) := by
    unfold rankOneRectangleLaw
    infer_instance
  exact uniform_event_error_add_independent _ (rankOneRectangleHaar p m n) ρ _
    (rankOneRectangleLaw_event_bound p m n r) A hA

/-- Uniform event convergence survives arbitrary independent probability noise, uniformly
in its law (so in particular the noise law can vary with the summand count). -/
theorem rankOneRectangleLaw_add_independent_uniform_event_limit (m n : ℕ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ ρ : Measure (Fin m → Fin n → ℤ_[p]), IsProbabilityMeasure ρ →
      ∀ A : Set (Fin m → Fin n → ℤ_[p]), MeasurableSet A →
        (((rankOneRectangleLaw p m n r).prod ρ).map
          (fun xy : (Fin m → Fin n → ℤ_[p]) × (Fin m → Fin n → ℤ_[p]) => xy.1 + xy.2)) A ≤
            rankOneRectangleHaar p m n A + ε ∧
        rankOneRectangleHaar p m n A ≤
          (((rankOneRectangleLaw p m n r).prod ρ).map
            (fun xy : (Fin m → Fin n → ℤ_[p]) × (Fin m → Fin n → ℤ_[p]) => xy.1 + xy.2)) A + ε := by
  filter_upwards [rankOneRectangleLaw_uniform_event_limit p m n hε] with r hr ρ hρ A hA
  have := hρ
  have : SFinite (rankOneRectangleLaw p m n r) := by
    unfold rankOneRectangleLaw
    infer_instance
  exact uniform_event_error_add_independent _ (rankOneRectangleHaar p m n) ρ ε hr A hA

end PadicHua
