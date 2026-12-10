module

public import LeanPadic.Singular.Numbers

/-! Closed singular strata and measurability of the actual singular-number
map, following Lemma 1.3 and the scaled-gamma reconstruction. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- All scalar-shifted gamma values characterize a singular stratum. -/
theorem singularWitness_iff_scaled_gamma {N : ℕ} (Z : FinMat p N) (k : DeltaN N) :
    singularWitness p Z k ↔ ∀ m : ℤ,
      (gamma p N ((p : ℚ_[p]) ^ m • Z) : ℝ) = (p : ℝ) ^ spectrumEnergy k m := by
  constructor
  · exact fun hk m => gamma_scaled_of_singularWitness p Z k hk m
  · intro h
    have heq : singularNumbers p N Z = k := by
      apply spectrum_eq_of_energy_eq
      intro m
      apply (pow_right_strictMono₀ (prime_real_one_lt p)).injective
      exact (gamma_scaled_of_singularWitness p Z _ (singularNumbers_spec p N Z) m).symm.trans (h m)
    rw [← heq]
    exact singularNumbers_spec p N Z

/-- A fixed extended integer singular spectrum defines a closed matrix stratum. -/
theorem isClosed_singularStratum (N : ℕ) (k : DeltaN N) :
    IsClosed {Z : FinMat p N | singularWitness p Z k} := by
  have hset : {Z : FinMat p N | singularWitness p Z k} =
      ⋂ m : ℤ, {Z | (gamma p N ((p : ℚ_[p]) ^ m • Z) : ℝ) =
        (p : ℝ) ^ spectrumEnergy k m} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, singularWitness_iff_scaled_gamma]
  rw [hset]
  apply isClosed_iInter
  intro m
  apply isClosed_eq _ continuous_const
  exact NNReal.continuous_coe.comp ((continuous_gamma p N).comp
    (continuous_const_smul ((p : ℚ_[p]) ^ m)))

/-- The exact measurable-stratum assertion in every finite dimension. -/
theorem singularStrataMeasurable (N : ℕ) (k : DeltaN N) :
    MeasurableSet {Z : FinMat p N | singularWitness p Z k} :=
  (isClosed_singularStratum p N k).measurableSet

/-- Fibers of the selected actual singular-number map are precisely its
already constructed singular strata. -/
theorem singularNumbers_fiber (N : ℕ) (k : DeltaN N) :
    (singularNumbers p N) ⁻¹' {k} = {Z | singularWitness p Z k} := by
  ext Z
  change singularNumbers p N Z = k ↔ singularWitness p Z k
  constructor
  · intro h
    rw [← h]
    exact singularNumbers_spec p N Z
  · exact singularNumbers_eq_of_witness p Z k

/-- The actual singular-number map is measurable, including at singular matrices. -/
theorem measurable_singularNumbers (N : ℕ) : Measurable (singularNumbers p N) := by
  apply measurable_to_countable'
  intro k
  rw [singularNumbers_fiber]
  exact singularStrataMeasurable p N k

@[simp] theorem diagEntry_eq_zero_iff (k : Exponent) :
    diagEntry p k = 0 ↔ k = ⊥ := by
  cases k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    simp [diagEntry, zpow_ne_zero _ hp]

/-- A decomposition contains a bottom singular exponent exactly when the
matrix has zero determinant. This is algebraic and makes no null-mass claim. -/
theorem det_eq_zero_iff_bottom_of_singularWitness {N : ℕ} (Z : FinMat p N)
    (k : DeltaN N) (hk : singularWitness p Z k) :
    Z.det = 0 ↔ ∃ j : Fin N, k.val j = ⊥ := by
  obtain ⟨B, C, rfl⟩ := hk
  have hB : (rationalMatrix p B).det ≠ 0 := by
    intro h
    have hnorm := norm_det_rationalMatrix p B
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hC : (rationalMatrix p C).det ≠ 0 := by
    intro h
    have hnorm := norm_det_rationalMatrix p C
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  simp only [Matrix.det_mul, Matrix.det_diagonal, mul_eq_zero, hB, hC,
    false_or, or_false, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    diagEntry_eq_zero_iff]

/-- The actual singular-number map detects the full-rank locus. -/
theorem det_eq_zero_iff_singularNumbers_bottom (N : ℕ) (Z : FinMat p N) :
    Z.det = 0 ↔ ∃ j : Fin N, (singularNumbers p N Z).val j = ⊥ :=
  det_eq_zero_iff_bottom_of_singularWitness p Z _ (singularNumbers_spec p N Z)

end PadicHua
