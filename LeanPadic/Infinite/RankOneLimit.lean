module

public import LeanPadic.Infinite.NoiseHaar
public import LeanPadic.Infinite.HaarFrames
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Ring.Units

/-! Finite rectangular sums of integral rank-one products. A unit row minor of
the Y matrix makes the conditional X-linear map exactly Haar preserving. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators Classical ENNReal
namespace PadicHua

/-- A continuous surjective additive homomorphism sends compact Haar probability to Haar probability. -/
theorem probability_addHaar_map_surjective {G H : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H] [SecondCountableTopology H]
    (μ : Measure G) (ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (f : G →+ H) (hf : Continuous f) (hsurj : Function.Surjective f) : μ.map f = ν := by
  let : (μ.map f).IsAddHaarMeasure := Measure.isAddHaarMeasure_map μ f hf hsurj (by simp)
  exact probability_addHaar_eq (μ.map f) ν

/-- A unit square row minor makes rectangular row-vector multiplication surjective. -/
theorem vecMul_surjective_of_unit_minor {R : Type*} [CommRing R] {r n : ℕ}
    (Y : Matrix (Fin r) (Fin n) R) (f : Fin n → Fin r)
    (hf : IsUnit (Matrix.of (fun a b : Fin n => Y (f a) b))) :
    Function.Surjective (fun x : Fin r → R => Matrix.vecMul x Y) := by
  intro z
  obtain ⟨u, hu⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr hf) z
  refine ⟨fun t => ∑ a : Fin n, if f a = t then u a else 0, ?_⟩
  funext j
  change (∑ t : Fin r, (∑ a : Fin n, if f a = t then u a else 0) * Y t j) = z j
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a : Fin n, u a * Y (f a) j := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [ite_mul, eq_comm]
    _ = z j := congrFun hu j

variable (p : ℕ) [Fact p.Prime]

/-- Product Haar probability on an integral rectangular array. -/
def rankOneRectangleHaar (m n : ℕ) : Measure (Fin m → Fin n → ℤ_[p]) :=
  Measure.pi (fun _ => Measure.pi (fun _ => integerHaar p))

instance rankOneRectangleHaar_isProbabilityMeasure (m n : ℕ) :
    IsProbabilityMeasure (rankOneRectangleHaar p m n) := by
  unfold rankOneRectangleHaar
  infer_instance

instance rankOneRectangleHaar_isAddHaarMeasure (m n : ℕ) :
    (rankOneRectangleHaar p m n).IsAddHaarMeasure := by
  unfold rankOneRectangleHaar
  let : ∀ _ : Fin m, (Measure.pi (fun _ : Fin n => integerHaar p)).IsAddHaarMeasure :=
    fun _ => Measure.pi.isAddHaarMeasure _
  exact Measure.pi.isAddHaarMeasure _

/-- The actual finite sum of r rank-one products, with Y fixed. -/
def rankOneRectangleMap {m n r : ℕ} (Y : Fin r → Fin n → ℤ_[p])
    (X : Fin m → Fin r → ℤ_[p]) : Fin m → Fin n → ℤ_[p] :=
  fun i j => ∑ t : Fin r, X i t * Y t j

/-- For fixed Y the actual rank-one sum is an additive homomorphism in X. -/
def rankOneRectangleAddHom {m n r : ℕ} (Y : Fin r → Fin n → ℤ_[p]) :
    (Fin m → Fin r → ℤ_[p]) →+ (Fin m → Fin n → ℤ_[p]) where
  toFun := rankOneRectangleMap p Y
  map_zero' := by ext i j; simp [rankOneRectangleMap]
  map_add' := by intro X Z; ext i j; simp [rankOneRectangleMap, add_mul, Finset.sum_add_distrib]

theorem continuous_rankOneRectangleMap {m n r : ℕ} (Y : Fin r → Fin n → ℤ_[p]) :
    Continuous (rankOneRectangleMap p (m := m) Y) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold rankOneRectangleMap
  fun_prop

theorem rankOneRectangleMap_surjective_of_unit_minor {m n r : ℕ}
    (Y : Fin r → Fin n → ℤ_[p]) (f : Fin n → Fin r)
    (hf : IsUnit (Matrix.of (fun a b : Fin n => Y (f a) b))) :
    Function.Surjective (rankOneRectangleMap p (m := m) Y) := by
  intro Z
  have hsurj := vecMul_surjective_of_unit_minor (Matrix.of Y) f hf
  choose X hX using fun i : Fin m => hsurj (Z i)
  exact ⟨X, funext hX⟩

/-- On every actual unit-minor frame, the conditional rank-one rectangle law is exactly product Haar. -/
theorem rankOneRectangleMap_haar_of_unit_minor {m n r : ℕ}
    (Y : Fin r → Fin n → ℤ_[p]) (f : Fin n → Fin r)
    (hf : IsUnit (Matrix.of (fun a b : Fin n => Y (f a) b))) :
    (rankOneRectangleHaar p m r).map (rankOneRectangleMap p Y) = rankOneRectangleHaar p m n :=
  probability_addHaar_map_surjective (rankOneRectangleHaar p m r) (rankOneRectangleHaar p m n)
    (rankOneRectangleAddHom p Y) (continuous_rankOneRectangleMap p Y)
    (rankOneRectangleMap_surjective_of_unit_minor p Y f hf)

/-- The actual rank-one law with independent Haar X and Y arrays. -/
def rankOneRectangleLaw (m n r : ℕ) : Measure (Fin m → Fin n → ℤ_[p]) :=
  ((rankOneRectangleHaar p m r).prod (rankOneRectangleHaar p r n)).map
    (fun XY => rankOneRectangleMap p XY.2 XY.1)

theorem continuous_rankOneRectangle_joint (m n r : ℕ) :
    Continuous (fun XY : (Fin m → Fin r → ℤ_[p]) × (Fin r → Fin n → ℤ_[p]) =>
      rankOneRectangleMap p XY.2 XY.1) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold rankOneRectangleMap
  fun_prop

/-- Y arrays with some integral unit row minor. -/
def rankOneUnitFrame (n r : ℕ) : Set (Fin r → Fin n → ℤ_[p]) :=
  {Y | ∃ f : Fin n → Fin r, IsUnit (Matrix.of (fun a b : Fin n => Y (f a) b))}

theorem measurableSet_rankOneUnitFrame (n r : ℕ) : MeasurableSet (rankOneUnitFrame p n r) := by
  unfold rankOneUnitFrame
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro f
  have heq : {Y : Fin r → Fin n → ℤ_[p] | IsUnit (Matrix.of (fun a b : Fin n => Y (f a) b))} =
      {Y | IsUnit (Matrix.of (fun a b : Fin n => Y (f a) b)).det} := by
    ext Y
    exact Matrix.isUnit_iff_isUnit_det _
  rw [heq]
  exact (Units.isOpen.preimage (by fun_prop)).measurableSet

/-- Every measurable event differs from product Haar by at most the probability of no unit frame.
The two additive inequalities avoid subtraction at the extended-real boundary. -/
theorem rankOneRectangleLaw_event_bound (m n r : ℕ)
    (A : Set (Fin m → Fin n → ℤ_[p])) (hA : MeasurableSet A) :
    rankOneRectangleLaw p m n r A ≤ rankOneRectangleHaar p m n A +
      rankOneRectangleHaar p r n (rankOneUnitFrame p n r)ᶜ ∧
    rankOneRectangleHaar p m n A ≤ rankOneRectangleLaw p m n r A +
      rankOneRectangleHaar p r n (rankOneUnitFrame p n r)ᶜ := by
  let μX := rankOneRectangleHaar p m r
  let μY := rankOneRectangleHaar p r n
  let H := rankOneRectangleHaar p m n
  let bad := (rankOneUnitFrame p n r)ᶜ
  let g := fun Y : Fin r → Fin n → ℤ_[p] => μX ((rankOneRectangleMap p Y) ⁻¹' A)
  have hbad : MeasurableSet bad := (measurableSet_rankOneUnitFrame p n r).compl
  have hg1 (Y : Fin r → Fin n → ℤ_[p]) : g Y ≤ 1 := by
    exact prob_le_one
  have hgood (Y : Fin r → Fin n → ℤ_[p]) (hY : Y ∉ bad) : g Y = H A := by
    have hframe : Y ∈ rankOneUnitFrame p n r := by simpa [bad] using hY
    obtain ⟨f, hf⟩ := hframe
    have heq := congrArg (fun μ : Measure (Fin m → Fin n → ℤ_[p]) => μ A)
      (rankOneRectangleMap_haar_of_unit_minor p (m := m) Y f hf)
    rw [Measure.map_apply (continuous_rankOneRectangleMap p Y).measurable hA] at heq
    exact heq
  have hlaw : rankOneRectangleLaw p m n r A = ∫⁻ Y, g Y ∂μY := by
    rw [rankOneRectangleLaw, Measure.map_apply (continuous_rankOneRectangle_joint p m n r).measurable hA,
      Measure.prod_apply_symm (hA.preimage (continuous_rankOneRectangle_joint p m n r).measurable)]
    rfl
  have hbint : (∫⁻ Y, bad.indicator (fun _ => (1 : ℝ≥0∞)) Y ∂μY) = μY bad := by
    simp [hbad]
  have hupper : (∫⁻ Y, g Y ∂μY) ≤ H A + μY bad := by
    calc
      _ ≤ ∫⁻ Y, H A + bad.indicator (fun _ => (1 : ℝ≥0∞)) Y ∂μY := by
        apply lintegral_mono
        intro Y
        by_cases hY : Y ∈ bad
        · simpa [hY] using (hg1 Y).trans (le_add_left le_rfl)
        · simp only [Set.indicator_of_notMem hY, add_zero, hgood Y hY, le_refl]
      _ = _ := by rw [lintegral_add_left measurable_const, hbint]; simp
  have hlower : H A ≤ (∫⁻ Y, g Y ∂μY) + μY bad := by
    calc
      _ = ∫⁻ _Y, H A ∂μY := by simp
      _ ≤ ∫⁻ Y, g Y + bad.indicator (fun _ => (1 : ℝ≥0∞)) Y ∂μY := by
        apply lintegral_mono
        intro Y
        by_cases hY : Y ∈ bad
        · have hh : H A ≤ 1 := prob_le_one
          simpa [hY] using hh.trans (le_add_left le_rfl)
        · simp only [Set.indicator_of_notMem hY, add_zero, hgood Y hY, le_refl]
      _ = _ := by rw [lintegral_add_right _ (measurable_const.indicator hbad), hbint]
  rw [hlaw]
  exact ⟨hupper, hlower⟩

end PadicHua
