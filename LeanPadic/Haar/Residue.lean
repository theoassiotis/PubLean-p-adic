module

public import LeanPadic.Haar.IntegerCompatibility
public import LeanPadic.Haar.MatrixInvariance
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Instances.ZMod

/-! The residue map sends compact integer Haar probability to uniform additive
Haar probability on the finite residue field. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

instance : MeasurableSpace (ZMod p) := borel (ZMod p)
instance : BorelSpace (ZMod p) := ⟨rfl⟩

/-- Congruence modulo p is equivalent to lying in the same open unit ball. -/
theorem toZMod_eq_iff_norm_sub_lt_one (x y : ℤ_[p]) :
    PadicInt.toZMod x = PadicInt.toZMod y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

/-- Reduction modulo p is locally constant, hence continuous. -/
theorem continuous_toZMod : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  rw [continuous_def]
  intro s hs
  apply Metric.isOpen_iff.mpr
  intro x hx
  refine ⟨1, zero_lt_one, ?_⟩
  intro y hy
  have hxy : PadicInt.toZMod y = PadicInt.toZMod x :=
    (toZMod_eq_iff_norm_sub_lt_one p y x).mpr (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)
  change PadicInt.toZMod y ∈ s
  rwa [hxy]

/-- Additive Haar probability on the finite residue field. -/
def residueHaar : Measure (ZMod p) :=
  Measure.addHaarMeasure
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by simp }

instance residueHaar_isProbabilityMeasure : IsProbabilityMeasure (residueHaar p) := by
  constructor
  exact Measure.addHaarMeasure_self

instance residueHaar_isAddHaarMeasure : Measure.IsAddHaarMeasure (residueHaar p) := by
  unfold residueHaar
  infer_instance

/-- Reduction sends compact integer Haar measure to finite-field Haar measure. -/
theorem integerHaar_map_toZMod :
    (integerHaar p).map (PadicInt.toZMod : ℤ_[p] → ZMod p) = residueHaar p := by
  have : Measure.IsAddHaarMeasure (integerHaar p) := by
    unfold integerHaar
    infer_instance
  have h := AddMonoidHom.measurePreserving
    (f := PadicInt.toZMod.toAddMonoidHom) (μ := integerHaar p) (ν := residueHaar p)
    (continuous_toZMod p) (ZMod.ringHom_surjective PadicInt.toZMod) (by simp)
  exact h.map_eq

/-- Every residue-field point has the same probability, namely 1/p. -/
theorem residueHaar_singleton (a : ZMod p) : residueHaar p {a} = (p : ℝ≥0∞)⁻¹ := by
  have hsum : (p : ℝ≥0∞) * residueHaar p {(0 : ZMod p)} = 1 := by
    calc
      _ = ∑ a : ZMod p, residueHaar p {a} := by
        simp only [Measure.addHaar_singleton, Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul]
      _ = residueHaar p Set.univ := by rw [sum_measure_singleton]; simp
      _ = 1 := measure_univ
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Measure.addHaar_singleton]
  calc
    _ = (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) * residueHaar p {(0 : ZMod p)}) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 (by finiteness), one_mul]
    _ = _ := by rw [hsum, mul_one]

end PadicHua
