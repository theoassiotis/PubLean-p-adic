module

public import LeanPadic.Singular.ScalarOrbit

/-! Proposition 3.1 proved for every constant full-rank integer spectrum.
Unequal exponents still require the general double-coset volume. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Classical BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem finiteSingularLaw31_constant {s : ℝ} (hs : -1 < s)
    (N : ℕ) (hN : 1 ≤ N) (k : ℤ) :
    finiteHua p s N {Z | singularWitness p Z
      (integerSpectrumParameter (constantIntegerSpectrum N k))} =
      ENNReal.ofReal (finiteSingularWeight p s N (constantIntegerSpectrum N k)) := by
  let D : FinMat p N := Matrix.diagonal (fun _ => diagEntry p (k : Exponent))
  have hD : singularWitness p D
      (integerSpectrumParameter (constantIntegerSpectrum N k)) := by
    refine ⟨1, 1, ?_⟩
    simp [D, integerSpectrumParameter, constantIntegerSpectrum]
  have hg : (gamma p N D : ℝ) = (p : ℝ) ^ ((N : ℝ) * max (k : ℝ) 0) := by
    rw [gamma_integerSpectrum p D _ hD]
    simp [constantIntegerSpectrum]
  have hp : (0 : ℝ) < p := lt_trans zero_lt_one (prime_real_one_lt p)
  have hC : 0 ≤ huaConstant p s N := (huaConstant_pos p hs N).le
  have hexp : (N : ℝ) * max (k : ℝ) 0 * (-s - 2 * N) + (k : ℝ) * (N : ℝ) ^ 2 =
      -(s + 2 * N) * (N : ℝ) * max (k : ℝ) 0 + (k : ℝ) * (N : ℝ) ^ 2 := by ring
  rw [finiteHua_singularStratum, matrixHaar_singularStratum_constant,
    finiteSingularWeight_constant p s N hN k]
  change ENNReal.ofReal (huaConstant p s N * (gamma p N D : ℝ) ^ (-s - 2 * N)) * _ = _
  rw [hg, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_intCast, ← Real.rpow_mul hp.le]
  push_cast
  rw [← mul_assoc, ← mul_assoc, mul_assoc (huaConstant p s N), ← Real.rpow_add hp]
  rw [hexp]

end PadicHua
