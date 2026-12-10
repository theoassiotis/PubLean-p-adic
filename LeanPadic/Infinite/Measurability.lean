module

public import LeanPadic.Infinite.Series
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Measurability of the actual Definition 1.1 random matrix and its parameter
law, arXiv:2009.04762v2. All sums are the sums, with their everywhere
convergence already proved in `Infinite.Series`. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators Classical ENNReal

namespace PadicHua

/-- The tail exponent is a countable infimum of coordinate maps. -/
theorem tailExponent_measurable : Measurable tailExponent := by
  unfold tailExponent
  simp only [sInf_range]
  exact Measurable.iInf (fun n => (measurable_pi_apply n).comp measurable_subtype_coe)

variable (p : ℕ) [Fact p.Prime]

/-- The diagonal coefficient is measurable, including its bottom value. -/
theorem diagEntry_measurable : Measurable (diagEntry p) :=
  measurable_of_countable _

/-- The random matrix is jointly measurable in its spectrum and unit-ball noise. -/
theorem randomEntry_jointly_measurable :
    Measurable (fun z : Delta × Noise p => randomEntry p z.1 z.2) := by
  have htail : Measurable (fun z : Delta × Noise p => tailExponent z.1) :=
    tailExponent_measurable.comp measurable_fst
  have hcoord (n : ℕ) : Measurable (fun z : Delta × Noise p => z.1.val n) :=
    (measurable_pi_apply n).comp (measurable_subtype_coe.comp measurable_fst)
  have hnoise (a : Fin 3) (n i : ℕ) :
      Measurable (fun z : Delta × Noise p => (z.2 (a, n, i) : ℚ_[p])) := by
    have hcont : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := continuous_subtype_val
    have hcoe : Measurable (fun x : ℤ_[p] => (x : ℚ_[p])) := hcont.measurable
    exact hcoe.comp ((measurable_pi_apply (a, n, i)).comp measurable_snd)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold randomEntry
  apply Measurable.add
  · apply Measurable.tsum
    intro n
    exact Measurable.ite (measurableSet_lt htail (hcoord n))
      ((((diagEntry_measurable p).comp (hcoord n)).mul (hnoise 0 n i)).mul (hnoise 1 n j))
      measurable_const
  · exact (((diagEntry_measurable p).comp htail).mul (hnoise 2 i j))

/-- Every fixed-spectrum random matrix is measurable. -/
theorem randomEntry_measurable (k : Delta) : Measurable (randomEntry p k) :=
  (randomEntry_jointly_measurable p).comp
    (f := fun ω : Noise p => (k, ω)) (measurable_const.prodMk measurable_id)

/-- Evaluating the actual mapped noise law on a measurable matrix event is
measurable in the spectrum parameter. -/
theorem ergodicLaw_measurable (A : Set (InfMat p)) (hA : MeasurableSet A) :
    Measurable (fun k : Delta => ergodicLaw p k A) := by
  have hset : MeasurableSet ((fun z : Delta × Noise p => randomEntry p z.1 z.2) ⁻¹' A) :=
    hA.preimage (randomEntry_jointly_measurable p)
  have hm := measurable_measure_prodMk_left (ν := noiseLaw p) hset
  convert hm using 1
  funext k
  rw [ergodicLaw, Measure.map_apply (randomEntry_measurable p k) hA]
  rfl

/-- Each actual Definition 1.1 law is a probability measure. -/
instance ergodicLaw_isProbabilityMeasure (k : Delta) : IsProbabilityMeasure (ergodicLaw p k) := by
  constructor
  rw [ergodicLaw, Measure.map_apply (randomEntry_measurable p k) MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ]

/-- The exact measurability conjunction required for Definition 1.1's laws. -/
theorem ergodicLawMeasurable :
    (∀ k : Delta, Measurable (randomEntry p k)) ∧
      ∀ A : Set (InfMat p), MeasurableSet A → Measurable (fun k => ergodicLaw p k A) :=
  ⟨randomEntry_measurable p, ergodicLaw_measurable p⟩

end PadicHua
