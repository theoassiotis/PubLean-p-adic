module

public import LeanPadic.Definitions

/-! Checked conventions and additive normalizations from §1.2, pp. 3–4,
of arXiv:2009.04762v2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

@[simp] theorem diagEntry_bot : diagEntry p ⊥ = 0 := rfl

@[simp] theorem norm_diagEntry_coe (k : ℤ) :
    ‖diagEntry p (k : Exponent)‖ = (p : ℝ) ^ k := by
  simpa only [diagEntry, neg_neg] using (Padic.norm_p_zpow (p := p) (-k))

@[simp] theorem scalarHaar_unitBall : scalarHaar p (unitBall p) = 1 :=
  Measure.addHaarMeasure_self

instance scalarHaar_sigmaFinite : SigmaFinite (scalarHaar p) := by
  unfold scalarHaar
  infer_instance

@[simp] theorem scalarHaar_norm_le_one : scalarHaar p {x | ‖x‖ ≤ 1} = 1 := by
  have h : (unitBall p : Set ℚ_[p]) = {x | ‖x‖ ≤ 1} := by
    ext x
    change dist x 0 ≤ 1 ↔ ‖x‖ ≤ 1
    rw [dist_zero_right]
  rw [← h]
  exact scalarHaar_unitBall p

instance integerHaar_isProbabilityMeasure : IsProbabilityMeasure (integerHaar p) := by
  constructor
  exact Measure.addHaarMeasure_self

instance noiseLaw_isProbabilityMeasure : IsProbabilityMeasure (noiseLaw p) := by
  unfold noiseLaw
  infer_instance

/-- The additive matrix Haar measure gives mass one to integral matrices. -/
theorem additiveHaarNormalization (N : ℕ) :
    matrixHaar p N {Z | ∀ i j, ‖Z i j‖ ≤ 1} = 1 := by
  have h : (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => scalarHaar p)))
      {Z : Fin N → Fin N → ℚ_[p] | ∀ i j, ‖Z i j‖ ≤ 1} = 1 := by
    have hset : {Z : Fin N → Fin N → ℚ_[p] | ∀ i j, ‖Z i j‖ ≤ 1} =
        Set.univ.pi (fun _ : Fin N => Set.univ.pi (fun _ : Fin N =>
          {x : ℚ_[p] | ‖x‖ ≤ 1})) := by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    rw [hset, Measure.pi_pi]
    simp only [Measure.pi_pi, scalarHaar_norm_le_one, Finset.prod_const_one]
  exact h

end PadicHua
