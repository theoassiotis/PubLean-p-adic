module

public import LeanPadic.Singular.FiniteIndexCount
public import LeanPadic.Singular.IndexReduction

/-! Proposition 3.1 of arXiv:2009.04762v2, with its actual source density,
additive Haar volume and proved numerical stabilizer index. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Classical BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Exact full-rank integer-spectrum Hua mass in every dimension. -/
theorem finiteSingularLaw31 {s : ℝ} (hs : -1 < s) (N : ℕ) (k : IntegerSpectrum N) :
    finiteHua p s N {Z | singularWitness p Z (integerSpectrumParameter k)} =
      ENNReal.ofReal (finiteSingularWeight p s N k) := by
  apply finiteSingularLaw31_of_stabilizer_index p hs N k
  have hD : ((∑ i : Fin N, ∑ j : Fin N, stabilizerEntryDepth k i j) : ℝ) =
      ∑ i : Fin N, ((N : ℝ) - 2 * i.val - 1) * (k.val i : ℝ) := by
    have h := sum_stabilizer_depths k
    simp only [stabilizerEntryDepth]
    exact_mod_cast h
  rw [diagonalStabilizer_index_real, ← Real.rpow_natCast]
  simp only [Nat.cast_sum]
  rw [hD]

end PadicHua
