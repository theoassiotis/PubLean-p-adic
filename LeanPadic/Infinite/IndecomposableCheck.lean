import LeanPadic.Infinite.Indecomposable
#print PadicHua.IsIndecomposable
#print axioms PadicHua.invariant_event_real_convex_split
#print axioms PadicHua.IsErgodic.isIndecomposable
#print axioms PadicHua.IsIndecomposable.isErgodic
#print axioms PadicHua.isErgodic_iff_isIndecomposable
#check PadicHua.isErgodic_iff_isIndecomposable
open MeasureTheory
example (p : ℕ) [Fact p.Prime] (μ : Measure (PadicHua.InfMat p)) :
    PadicHua.IsErgodic p μ ↔
      IsProbabilityMeasure μ ∧ PadicHua.IsInvariant p μ ∧
        ∀ t : ℝ, 0 < t → t < 1 → ∀ μ1 μ2 : Measure (PadicHua.InfMat p),
          IsProbabilityMeasure μ1 → PadicHua.IsInvariant p μ1 →
          IsProbabilityMeasure μ2 → PadicHua.IsInvariant p μ2 →
          μ = ENNReal.ofReal t • μ1 + ENNReal.ofReal (1 - t) • μ2 → μ1 = μ ∧ μ2 = μ :=
  PadicHua.isErgodic_iff_isIndecomposable p μ
example (μ : Measure (PadicHua.InfMat 2)) :
    PadicHua.IsErgodic 2 μ ↔ PadicHua.IsIndecomposable 2 μ :=
  PadicHua.isErgodic_iff_isIndecomposable 2 μ
example (p : ℕ) [Fact p.Prime] (k : PadicHua.Delta) :
    PadicHua.IsIndecomposable p (PadicHua.ergodicLaw p k) :=
  (PadicHua.isErgodic_iff_isIndecomposable p _).mp (PadicHua.ergodicLaw_isErgodic p k)
