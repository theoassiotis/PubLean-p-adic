module

public import LeanPadic.Infinite.OrbitalMeasure
public import LeanPadic.Infinite.Action
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Actual zero-padded projections of finite orbital probabilities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- A finite matrix viewed in a fixed corner, padded by zeros when needed. -/
def finiteMatrixCorner (L : ℕ) {N : ℕ} (Z : FinMat p N) : FinMat p L :=
  fun i j => if hi : i.val < N then if hj : j.val < N then Z ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

theorem continuous_finiteMatrixCorner (L N : ℕ) :
    Continuous (finiteMatrixCorner p L (N := N)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold finiteMatrixCorner
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
  · exact continuous_const

theorem finiteMatrixCorner_eq_submatrix {L N : ℕ} (h : L ≤ N) (Z : FinMat p N) :
    finiteMatrixCorner p L Z = Z.submatrix (Fin.castLE h) (Fin.castLE h) := by
  funext i j
  simp only [finiteMatrixCorner, dite_eq_left (lt_of_lt_of_le i.isLt h),
    dite_eq_left (lt_of_lt_of_le j.isLt h)]
  rfl

@[simp] theorem finiteMatrixCorner_corner {L N : ℕ} (h : L ≤ N) (Z : InfMat p) :
    finiteMatrixCorner p L (corner p N Z) = corner p L Z := by
  rw [finiteMatrixCorner_eq_submatrix p h]
  rfl

/-- The actual fixed-corner marginal of a finite orbital probability. -/
def projectedFiniteOrbitalMeasure (L : ℕ) {N : ℕ} (k : DeltaN N) : Measure (FinMat p L) :=
  (finiteOrbitalMeasure p k).map (finiteMatrixCorner p L)

instance projectedFiniteOrbitalMeasure_isProbabilityMeasure (L : ℕ) {N : ℕ} (k : DeltaN N) :
    IsProbabilityMeasure (projectedFiniteOrbitalMeasure p L k) := by
  unfold projectedFiniteOrbitalMeasure
  infer_instance

theorem measurable_projectedFiniteOrbitalMeasure (L N : ℕ) :
    Measurable (projectedFiniteOrbitalMeasure p L (N := N)) := measurable_of_countable _

/-- Infinite two-sided invariance implies actual finite-corner invariance. -/
theorem invariant_corner_map_finiteAction (μ : Measure (InfMat p)) (hinv : IsInvariant p μ)
    (N : ℕ) (B C : IntegralGL p N) :
    (μ.map (corner p N)).map (finiteAction p B C) = μ.map (corner p N) := by
  have heq : finiteAction p B C ∘ corner p N = corner p N ∘ action p B C := by
    funext Z
    exact (corner_action p B C Z).symm
  rw [Measure.map_map (continuous_finiteAction p B C).measurable (measurable_corner p N),
    heq, ← Measure.map_map (measurable_corner p N) (measurable_action p B C), hinv N B C]

/-- Every sufficiently large finite-corner orbital mixture has exactly the fixed
corner law of the original invariant probability. -/
theorem invariant_corner_projectedOrbital_bind (μ : Measure (InfMat p)) [IsProbabilityMeasure μ]
    (hinv : IsInvariant p μ) {L N : ℕ} (hLN : L ≤ N) :
    μ.map (corner p L) = μ.bind (fun Z => projectedFiniteOrbitalMeasure p L
      (singularNumbers p N (corner p N Z))) := by
  have havg := finiteInvariant_orbital_disintegration p (μ.map (corner p N))
    (invariant_corner_map_finiteAction p μ hinv N)
  have hproj : (μ.map (corner p N)).map (finiteMatrixCorner p L) = μ.map (corner p L) := by
    rw [Measure.map_map (continuous_finiteMatrixCorner p L N).measurable (measurable_corner p N)]
    congr 1
    funext Z
    exact finiteMatrixCorner_corner p hLN Z
  rw [← hproj]
  conv_lhs => rw [havg]
  rw [Measure.map_bind (measurable_finiteOrbitalMeasure p N).aemeasurable
    (continuous_finiteMatrixCorner p L N).measurable.aemeasurable]
  change ((μ.map (corner p N)).map (singularNumbers p N)).bind
    (projectedFiniteOrbitalMeasure p L) = _
  rw [Measure.bind_map (measurable_singularNumbers p N).aemeasurable
      (measurable_projectedFiniteOrbitalMeasure p L N).aemeasurable]
  have hm : Measurable (fun X : FinMat p N =>
      projectedFiniteOrbitalMeasure p L (singularNumbers p N X)) :=
    (measurable_projectedFiniteOrbitalMeasure p L N).comp (measurable_singularNumbers p N)
  rw [Measure.bind_map (measurable_corner p N).aemeasurable hm.aemeasurable]

end PadicHua
