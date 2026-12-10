module

public import LeanPadic.Singular.Strata
public import LeanPadic.Haar.FullRank

/-! Finite Hua singular strata: density reduction and the missing-rank boundary.
The double-coset additive volume in Proposition 3.1 is supplied downstream by
`OrbitVolume` and `FiniteLaw`. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- On a full-rank integer spectrum, Definition 1.4 has its literal source
real exponent, without assigning a real value to the bottom exponent. -/
theorem gamma_integerSpectrum {N : ℕ} (Z : FinMat p N) (k : IntegerSpectrum N)
    (hk : singularWitness p Z (integerSpectrumParameter k)) :
    (gamma p N Z : ℝ) = (p : ℝ) ^ (∑ j : Fin N, max (k.val j : ℝ) 0) := by
  rw [gammaMatchesDefinition14 p N Z _ hk,
    Real.rpow_sum_of_pos (lt_trans zero_lt_one (prime_real_one_lt p))]
  apply Finset.prod_congr rfl
  intro j _
  change (if (0 : Exponent) < (k.val j : Exponent) then
    ‖diagEntry p (k.val j : Exponent)‖ else 1) = _
  rw [norm_diagEntry_coe]
  have hcast : (0 : Exponent) < (k.val j : Exponent) ↔ (0 : ℤ) < k.val j :=
    WithBot.coe_lt_coe
  simp only [hcast]
  by_cases hj : 0 < k.val j
  · have hjr : (0 : ℝ) ≤ (k.val j : ℝ) := by exact_mod_cast hj.le
    simp only [hj, ite_true, max_eq_left hjr, Real.rpow_intCast]
  · have hjr : (k.val j : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hj
    simp only [hj, ite_false, max_eq_right hjr, Real.rpow_zero]

theorem huaDensity_eq_of_singularWitness (s : ℝ) {N : ℕ}
    (Z : FinMat p N) (k : DeltaN N) (hk : singularWitness p Z k) :
    huaDensity p s N Z =
      huaDensity p s N (Matrix.diagonal (fun j => diagEntry p (k.val j))) := by
  unfold huaDensity
  rw [gammaMatchesDefinition14 p N Z k hk, gamma_diagonal_parameter]

/-- The Hua mass of a singular stratum is its actual additive volume times
the constant density there. This does not assume or prove that volume. -/
theorem finiteHua_singularStratum (s : ℝ) (N : ℕ) (k : DeltaN N) :
    finiteHua p s N {Z | singularWitness p Z k} =
      huaDensity p s N (Matrix.diagonal (fun j => diagEntry p (k.val j))) *
        matrixHaar p N {Z | singularWitness p Z k} := by
  rw [finiteHua, withDensity_apply _ (singularStrataMeasurable p N k)]
  calc
    _ = ∫⁻ _ in {Z : FinMat p N | singularWitness p Z k},
        huaDensity p s N (Matrix.diagonal (fun j => diagEntry p (k.val j)))
        ∂matrixHaar p N := by
      apply setLIntegral_congr_fun (singularStrataMeasurable p N k)
      intro Z hZ
      exact huaDensity_eq_of_singularWitness p s Z k hZ
    _ = _ := by simp

/-- Every bottom-containing stratum has zero Hua mass, for all real s. -/
theorem finiteHua_singularStratum_eq_zero (s : ℝ) (N : ℕ) (k : DeltaN N)
    (hk : ∃ j : Fin N, k.val j = ⊥) :
    finiteHua p s N {Z | singularWitness p Z k} = 0 := by
  apply measure_mono_null (t := {Z : FinMat p N | Z.det = 0}) _
    (finiteHua_det_zero p s N)
  intro Z hZ
  exact (det_eq_zero_iff_bottom_of_singularWitness p Z k hZ).mpr hk

/-- The actual Sing_N pushforward mass equals the relational stratum mass. -/
theorem singularNumbers_law_singleton (s : ℝ) (N : ℕ) (k : DeltaN N) :
    ((finiteHua p s N).map (singularNumbers p N)) {k} =
      finiteHua p s N {Z | singularWitness p Z k} := by
  rw [Measure.map_apply (measurable_singularNumbers p N) (measurableSet_singleton _),
    singularNumbers_fiber]

/-- The actual Sing_N pushforward gives no mass to bottom-containing tuples. -/
theorem singularNumbers_law_bottom (s : ℝ) (N : ℕ) :
    ((finiteHua p s N).map (singularNumbers p N))
      {k | ∃ j : Fin N, k.val j = ⊥} = 0 := by
  have hset : MeasurableSet {k : DeltaN N | ∃ j : Fin N, k.val j = ⊥} :=
    (Set.to_countable _).measurableSet
  rw [Measure.map_apply (measurable_singularNumbers p N) hset]
  have heq : (singularNumbers p N) ⁻¹' {k | ∃ j : Fin N, k.val j = ⊥} =
      {Z : FinMat p N | Z.det = 0} := by
    ext Z
    exact (det_eq_zero_iff_singularNumbers_bottom p N Z).symm
  rw [heq, finiteHua_det_zero]

end PadicHua
