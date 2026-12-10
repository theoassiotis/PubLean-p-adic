module

public import LeanPadic.Singular.HuaStrata
public import LeanPadic.QSeries

/-! Exact Proposition 3.1 reduction to the additive double-coset volume.
The explicit volume hypothesis records the remaining Macdonald input. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Classical BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem finiteSingularLaw31_of_additive_volume {s : ℝ} (hs : -1 < s)
    (N : ℕ) (k : IntegerSpectrum N)
    (additive_volume :
      matrixHaar p N {Z | singularWitness p Z (integerSpectrumParameter k)} =
        ENNReal.ofReal ((p : ℝ) ^
          (-(∑ j : Fin N, (2 * (j.val : ℝ) + 1 - 2 * N) * (k.val j : ℝ))) *
          qPochhammer (q p) (q p) N ^ 2 /
            ∏ i ∈ Finset.univ.image k.val,
              qPochhammer (q p) (q p) (finiteMultiplicity k i))) :
    finiteHua p s N {Z | singularWitness p Z (integerSpectrumParameter k)} =
      ENNReal.ofReal (finiteSingularWeight p s N k) := by
  let D : FinMat p N := Matrix.diagonal (fun j => diagEntry p (k.val j : Exponent))
  have hD : singularWitness p D (integerSpectrumParameter k) := by
    refine ⟨1, 1, ?_⟩
    simp [D, integerSpectrumParameter]
  have hp : (0 : ℝ) < p := lt_trans zero_lt_one (prime_real_one_lt p)
  have hC : 0 ≤ huaConstant p s N := (huaConstant_pos p hs N).le
  rw [finiteHua_singularStratum, additive_volume]
  change ENNReal.ofReal (huaConstant p s N * (gamma p N D : ℝ) ^ (-s - 2 * N)) * _ = _
  rw [gamma_integerSpectrum p D k hD, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold finiteSingularWeight
  rw [← Real.rpow_mul hp.le]
  have hexp :
      (∑ j : Fin N, max (k.val j : ℝ) 0) * (-s - 2 * N) +
        -(∑ j : Fin N, (2 * (j.val : ℝ) + 1 - 2 * N) * (k.val j : ℝ)) =
      -(s + 2 * N) * (∑ j : Fin N, max (k.val j : ℝ) 0) -
        ∑ j : Fin N, (2 * (j.val : ℝ) + 1 - 2 * N) * (k.val j : ℝ) := by ring
  rw [mul_div_assoc, ← mul_assoc, mul_assoc (huaConstant p s N),
    ← Real.rpow_add hp, hexp, ← mul_div_assoc]

end PadicHua
