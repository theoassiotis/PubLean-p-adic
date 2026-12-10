module

public import LeanPadic.Conventions
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Compatibility of the compact additive Haar probability on the p-adic
integers with the unit-ball normalization of additive Haar measure on the field.
This discharges the representation adapter accompanying §1.2 of
arXiv:2009.04762v2, pp. 3–4. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Pulling field Haar measure back along the open inclusion of the integers
recovers the normalized compact additive Haar measure. -/
theorem scalarHaar_comap_eq_integerHaar :
    (scalarHaar p).comap (fun x : ℤ_[p] => (x : ℚ_[p])) = integerHaar p := by
  let f : ℤ_[p] →+ ℚ_[p] := PadicInt.Coe.ringHom.toAddMonoidHom
  have hf : Topology.IsOpenEmbedding f := PadicInt.isOpenEmbedding_coe
  have : Measure.IsAddHaarMeasure (scalarHaar p) := by
    unfold scalarHaar
    infer_instance
  have : Measure.IsAddHaarMeasure (integerHaar p) := by
    unfold integerHaar
    infer_instance
  have : Measure.IsAddHaarMeasure ((scalarHaar p).comap f) :=
    Measure.IsAddHaarMeasure.comap (mH := inferInstance) (scalarHaar p) hf
  have : IsProbabilityMeasure ((scalarHaar p).comap f) := by
    constructor
    rw [hf.measurableEmbedding.comap_apply]
    change scalarHaar p (Subtype.val '' Set.univ) = 1
    rw [Set.image_univ, Subtype.range_coe]
    exact scalarHaar_norm_le_one p
  change (scalarHaar p).comap f = integerHaar p
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Haar probability on the integers embeds as normalized field Haar restricted
to the closed unit ball. -/
theorem integerHaar_map_coe :
    (integerHaar p).map (fun x : ℤ_[p] => (x : ℚ_[p])) =
      (scalarHaar p).restrict {x | ‖x‖ ≤ 1} := by
  rw [← scalarHaar_comap_eq_integerHaar p]
  have hf : Topology.IsOpenEmbedding (fun x : ℤ_[p] => (x : ℚ_[p])) :=
    PadicInt.isOpenEmbedding_coe
  have he : MeasurableEmbedding (fun x : ℤ_[p] => (x : ℚ_[p])) :=
    hf.measurableEmbedding
  have h := he.map_comap (scalarHaar p)
  calc
    _ = (scalarHaar p).restrict (Set.range (fun x : ℤ_[p] => (x : ℚ_[p]))) := h
    _ = _ := by
      congr 1
      exact Subtype.range_coe

/-- The complete integer-Haar representation compatibility statement. -/
theorem integerHaarCompatibility :
    IsProbabilityMeasure (integerHaar p) ∧
      (integerHaar p).map (fun x : ℤ_[p] => (x : ℚ_[p])) =
        (scalarHaar p).restrict {x | ‖x‖ ≤ 1} :=
  ⟨inferInstance, integerHaar_map_coe p⟩

end PadicHua
