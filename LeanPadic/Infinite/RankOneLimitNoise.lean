module

public import LeanPadic.Infinite.RankOneLimitConvergence

/-! Exact compatibility of the finite independent-array rank-one law with the
 X/Y coordinates of Definition 1.1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Any injectively selected finite rectangular array of noise has product Haar law. -/
theorem noiseLaw_map_finite_rankOne_array (m n : ℕ) (f : Fin m × Fin n → NoiseIndex)
    (hf : Function.Injective f) :
    (noiseLaw p).map (fun ω i j => ω (f (i, j))) = rankOneRectangleHaar p m n := by
  have hflat := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : NoiseIndex => integerHaar p) hf
  calc
    _ = ((noiseLaw p).map (fun ω z => ω (f z))).map
        (MeasurableEquiv.curry (Fin m) (Fin n) ℤ_[p]) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [noiseLaw, hflat, Measure.infinitePi_map_curry
        (fun _ : Fin m => fun _ : Fin n => integerHaar p)]
      simp only [Measure.infinitePi_eq_pi, rankOneRectangleHaar]

/-- The X rows used in the actual source rank-one sum. -/
def rankOneXProjection (m r : ℕ) (ω : Noise p) : Fin m → Fin r → ℤ_[p] :=
  fun i t => ω (0, t.val, i.val)

theorem noiseLaw_map_rankOneXProjection (m r : ℕ) :
    (noiseLaw p).map (rankOneXProjection p m r) = rankOneRectangleHaar p m r := by
  apply noiseLaw_map_finite_rankOne_array p m r (fun z => (0, z.2.val, z.1.val))
  intro a b hab
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun z : NoiseIndex => z.2.2) hab
  · apply Fin.ext
    exact congrArg (fun z : NoiseIndex => z.2.1) hab

/-- The finite X and Y arrays in Definition 1.1 are genuinely independent. -/
theorem rankOneXYProjection_indep (m n r : ℕ) :
    IndepFun (rankOneXProjection p m r) (rankOneYProjection p n r) (noiseLaw p) := by
  let S : Set NoiseIndex := {t | t.1 = 0}
  let T : Set NoiseIndex := {t | t.1 = 1}
  have hd : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro t hs ht
    have hh : (0 : Fin 3) = 1 := hs.symm.trans ht
    norm_num at hh
  have hind : iIndepFun (fun i (ω : Noise p) => ω i) (noiseLaw p) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hr := hind.indepFun_set S T hd (fun _ => measurable_pi_apply _)
  have hr' := hr.comp
    (show Measurable (fun x : S → ℤ_[p] => fun (i : Fin m) (t : Fin r) =>
      x ⟨(0, t.val, i.val), rfl⟩) from by fun_prop)
    (show Measurable (fun y : T → ℤ_[p] => fun (t : Fin r) (j : Fin n) =>
      y ⟨(1, t.val, j.val), rfl⟩) from by fun_prop)
  change IndepFun (fun ω : Noise p => fun (i : Fin m) (t : Fin r) => ω (0, t.val, i.val))
    (fun ω : Noise p => fun (t : Fin r) (j : Fin n) => ω (1, t.val, j.val)) (noiseLaw p)
  simpa only [Function.comp_def] using hr'

/-- The joint actual source projections have the required independent product Haar law. -/
theorem noiseLaw_map_rankOneXYProjection (m n r : ℕ) :
    (noiseLaw p).map (fun ω => (rankOneXProjection p m r ω, rankOneYProjection p n r ω)) =
      (rankOneRectangleHaar p m r).prod (rankOneRectangleHaar p r n) := by
  rw [IndepFun.map_prod_eq_prod_map_map
    (show Measurable (rankOneXProjection p m r) from by fun_prop [rankOneXProjection]).aemeasurable
    (show Measurable (rankOneYProjection p n r) from by fun_prop [rankOneYProjection]).aemeasurable (rankOneXYProjection_indep p m n r),
    noiseLaw_map_rankOneXProjection, noiseLaw_map_rankOneYProjection]

/-- The actual first-r rank-one sum from Definition 1.1, without an exponent scale. -/
def rankOneNoiseRectangle (m n r : ℕ) (ω : Noise p) : Fin m → Fin n → ℤ_[p] :=
  fun i j => ∑ t : Fin r, ω (0, t.val, i.val) * ω (1, t.val, j.val)

/-- The genuine source-noise rank-one sum has exactly the finite-array law used above. -/
theorem noiseLaw_map_rankOneNoiseRectangle (m n r : ℕ) :
    (noiseLaw p).map (rankOneNoiseRectangle p m n r) = rankOneRectangleLaw p m n r := by
  rw [rankOneRectangleLaw, ← noiseLaw_map_rankOneXYProjection p m n r,
    Measure.map_map (continuous_rankOneRectangle_joint p m n r).measurable
      (by fun_prop [rankOneXProjection, rankOneYProjection])]
  rfl

/-- Genuine source rank-one sums converge to product Haar uniformly over all measurable events. -/
theorem rankOneNoiseRectangle_uniform_event_limit (m n : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ A : Set (Fin m → Fin n → ℤ_[p]), MeasurableSet A →
      ((noiseLaw p).map (rankOneNoiseRectangle p m n r)) A ≤ rankOneRectangleHaar p m n A + ε ∧
      rankOneRectangleHaar p m n A ≤ ((noiseLaw p).map (rankOneNoiseRectangle p m n r)) A + ε := by
  simpa only [noiseLaw_map_rankOneNoiseRectangle] using
    rankOneRectangleLaw_uniform_event_limit p m n hε

end PadicHua
