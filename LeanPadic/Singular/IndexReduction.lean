module

public import LeanPadic.Singular.OrbitVolume
public import LeanPadic.Singular.LawReduction
public import LeanPadic.Singular.IndexExponent

/-! Actual determinant and exponent adapters from a stabilizer index to the
source double-coset mass. The numerical index hypothesis remains explicit. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal Classical BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem norm_det_singularDiagonalUnit {N : ℕ} (k : IntegerSpectrum N) :
    ‖(singularDiagonalUnit p k).val.det‖ =
      (p : ℝ) ^ (∑ j : Fin N, (k.val j : ℝ)) := by
  simp only [singularDiagonalUnit, Matrix.det_diagonal, norm_prod, norm_diagEntry_coe]
  simp only [← Real.rpow_intCast]
  exact (Real.rpow_sum_of_pos (lt_trans zero_lt_one (prime_real_one_lt p)) _ _).symm

theorem matrixHaar_singularStratum_eq_index_explicit {N : ℕ} (k : IntegerSpectrum N) :
    matrixHaar p N {Z | singularWitness p Z (integerSpectrumParameter k)} =
      (integralConjugationStabilizer p (singularDiagonalUnit p k)).index *
        (ENNReal.ofReal ((p : ℝ) ^ ((N : ℝ) * ∑ j : Fin N, (k.val j : ℝ))) *
          ENNReal.ofReal (qPochhammer (q p) (q p) N)) := by
  rw [matrixHaar_singularStratum_eq_index, matrixHaar_integralGLSet]
  congr 2
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp only [NNReal.coe_pow, coe_nnnorm, norm_det_singularDiagonalUnit]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]

theorem finiteSingularLaw31_of_stabilizer_index {s : ℝ} (hs : -1 < s)
    (N : ℕ) (k : IntegerSpectrum N)
    (stabilizer_index :
      ((integralConjugationStabilizer p (singularDiagonalUnit p k)).index : ℝ) =
        (p : ℝ) ^ (∑ j : Fin N, ((N : ℝ) - 2 * j.val - 1) * (k.val j : ℝ)) *
          qPochhammer (q p) (q p) N /
            ∏ i ∈ Finset.univ.image k.val,
              qPochhammer (q p) (q p) (finiteMultiplicity k i)) :
    finiteHua p s N {Z | singularWitness p Z (integerSpectrumParameter k)} =
      ENNReal.ofReal (finiteSingularWeight p s N k) := by
  apply finiteSingularLaw31_of_additive_volume p hs N k
  rw [matrixHaar_singularStratum_eq_index_explicit]
  have hcast : ((integralConjugationStabilizer p (singularDiagonalUnit p k)).index : ℝ≥0∞) =
      ENNReal.ofReal (((integralConjugationStabilizer p (singularDiagonalUnit p k)).index : ℕ) : ℝ) := by
    simp
  rw [hcast, stabilizer_index]
  have hp : (0 : ℝ) < p := lt_trans zero_lt_one (prime_real_one_lt p)
  have hQ := (q_pochhammer_pos p N).le
  have hden : 0 ≤ ∏ i ∈ Finset.univ.image k.val,
      qPochhammer (q p) (q p) (finiteMultiplicity k i) := by
    exact Finset.prod_nonneg (fun i _ => (q_pochhammer_pos p (finiteMultiplicity k i)).le)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hexp :
      (∑ j : Fin N, ((N : ℝ) - 2 * j.val - 1) * (k.val j : ℝ)) +
        (N : ℝ) * (∑ j : Fin N, (k.val j : ℝ)) =
      -(∑ j : Fin N, (2 * (j.val : ℝ) + 1 - 2 * N) * (k.val j : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_assoc ((p : ℝ) ^ _),
    mul_comm (qPochhammer (q p) (q p) N), ← mul_assoc,
    ← Real.rpow_add hp, hexp]
  ring

end PadicHua
