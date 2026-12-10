module

public import LeanPadic.Definitions
public import Mathlib.MeasureTheory.Constructions.Projective

/-! Square corners determine a finite measure on infinite matrices. This is
the uniqueness assertion in the passage following Proposition 1.5 of
arXiv:2009.04762v2, p. 6; existence is a separate calculation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical

namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Equality of every nonempty square-corner marginal determines a finite
measure on infinite matrices. Only one measure needs an a priori finiteness
assumption; equality of the marginals forces the other to be finite as well. -/
theorem measure_eq_of_corner_eq (μ ν : Measure (InfMat p)) [IsFiniteMeasure μ]
    (hcorner : ∀ N : ℕ, 1 ≤ N → μ.map (corner p N) = ν.map (corner p N)) :
    μ = ν := by
  let e : (ℕ × ℕ → ℚ_[p]) ≃ᵐ InfMat p := MeasurableEquiv.curry ℕ ℕ ℚ_[p]
  apply e.symm.map_measurableEquiv_injective
  have hfinite (I : Finset (ℕ × ℕ)) :
      (μ.map e.symm).map I.restrict = (ν.map e.symm).map I.restrict := by
    let N := I.sup (fun ij => max ij.1 ij.2) + 1
    have hfst (ij : I) : ij.val.1 < N := by
      apply lt_of_le_of_lt (Nat.le_max_left ij.val.1 ij.val.2)
      exact Nat.lt_succ_of_le
        (Finset.le_sup (f := fun ij : ℕ × ℕ => max ij.1 ij.2) ij.property)
    have hsnd (ij : I) : ij.val.2 < N := by
      apply lt_of_le_of_lt (Nat.le_max_right ij.val.1 ij.val.2)
      exact Nat.lt_succ_of_le
        (Finset.le_sup (f := fun ij : ℕ × ℕ => max ij.1 ij.2) ij.property)
    let g : FinMat p N → (I → ℚ_[p]) := fun Z ij =>
      Z ⟨ij.val.1, hfst ij⟩ ⟨ij.val.2, hsnd ij⟩
    have hg : Measurable g := by
      apply Measurable.of_eval
      intro ij
      exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    have hc : Measurable (corner p N) := by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    have hr : Measurable (I.restrict : (ℕ × ℕ → ℚ_[p]) → (I → ℚ_[p])) := by
      apply Measurable.of_eval
      intro ij
      exact measurable_pi_apply _
    have hcomp : I.restrict ∘ e.symm = g ∘ corner p N := rfl
    calc
      _ = μ.map (I.restrict ∘ e.symm) := Measure.map_map hr e.symm.measurable
      _ = (μ.map (corner p N)).map g := by rw [hcomp, Measure.map_map hg hc]
      _ = (ν.map (corner p N)).map g := by rw [hcorner N (by dsimp [N]; omega)]
      _ = ν.map (I.restrict ∘ e.symm) := by rw [hcomp, Measure.map_map hg hc]
      _ = _ := (Measure.map_map hr e.symm.measurable).symm
  exact IsProjectiveLimit.unique
    (P := fun I : Finset (ℕ × ℕ) => (μ.map e.symm).map I.restrict)
    (fun _ => rfl) (fun I => (hfinite I).symm)

/-- An infinite Hua probability measure with the prescribed finite corners is
unique, conditional only on the `IsInfiniteHua` properties. This does
not assert that such a measure exists. -/
theorem infiniteHua_unique (s : ℝ) (μ ν : Measure (InfMat p))
    (hμ : IsInfiniteHua p s μ) (hν : IsInfiniteHua p s ν) : μ = ν := by
  let : IsProbabilityMeasure μ := hμ.1
  apply measure_eq_of_corner_eq p μ ν
  intro N hN
  exact (hμ.2 N hN).trans (hν.2 N hN).symm

end PadicHua
