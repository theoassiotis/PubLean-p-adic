module

public import LeanPadic.Infinite.Action
public import LeanPadic.Infinite.Measurability

/-! Constant-spectrum special cases of Definition 1.1. In particular the
all-bottom parameter gives the actual ergodic point mass at the zero matrix. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace PadicHua

def constantParameter (c : Exponent) : Delta := ⟨fun _ => c, antitone_const⟩

@[simp] theorem tailExponent_constantParameter (c : Exponent) :
    tailExponent (constantParameter c) = c := by
  simp [tailExponent, constantParameter]

variable (p : ℕ) [Fact p.Prime]

theorem randomEntry_constantParameter (c : Exponent) (ω : Noise p) (i j : ℕ) :
    randomEntry p (constantParameter c) ω i j =
      diagEntry p c * (ω (2, i, j) : ℚ_[p]) := by
  unfold randomEntry
  rw [tailExponent_constantParameter]
  simp [constantParameter]

@[simp] theorem randomEntry_bottom (ω : Noise p) :
    randomEntry p (constantParameter ⊥) ω = 0 := by
  funext i j
  simp [randomEntry_constantParameter]

@[simp] theorem ergodicLaw_bottom :
    ergodicLaw p (constantParameter ⊥) = Measure.dirac (0 : InfMat p) := by
  unfold ergodicLaw
  have hf : randomEntry p (constantParameter ⊥) = fun _ => (0 : InfMat p) := by
    funext ω
    exact randomEntry_bottom p ω
  rw [hf]
  simp

@[simp] theorem action_zero {N : ℕ} (B C : IntegralGL p N) :
    action p B C (0 : InfMat p) = 0 := by
  funext i j
  simp [action, leftAction, rightAction]

theorem dirac_zero_isInvariant : IsInvariant p (Measure.dirac (0 : InfMat p)) := by
  intro N B C
  simp only [Measure.map_dirac' (measurable_action p B C), action_zero]

theorem dirac_zero_isErgodic : IsErgodic p (Measure.dirac (0 : InfMat p)) := by
  refine ⟨inferInstance, dirac_zero_isInvariant p, ?_⟩
  intro A hA _
  by_cases h0 : (0 : InfMat p) ∈ A
  · right
    simp [Measure.dirac_apply' _ hA.compl, h0]
  · left
    simp [Measure.dirac_apply' _ hA, h0]

theorem ergodicLaw_bottom_isErgodic :
    IsErgodic p (ergodicLaw p (constantParameter ⊥)) := by
  rw [ergodicLaw_bottom]
  exact dirac_zero_isErgodic p

end PadicHua
