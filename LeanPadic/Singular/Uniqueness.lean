module

public import LeanPadic.Haar.GammaDiagonal
public import LeanPadic.Singular.Counts
public import LeanPadic.QSeries

/-! Uniqueness in Lemma 1.3, recovered from gamma at all scalar scales.
This proves uniqueness of actual witnesses, without assuming existence. -/
@[expose] public section
noncomputable section
open scoped BigOperators

namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem max_one_norm_scaled_diagEntry (m : ℤ) (k : Exponent) :
    max 1 ‖(p : ℚ_[p]) ^ m * diagEntry p k‖ =
      (p : ℝ) ^ clippedExponent m k := by
  have hp : (0 : ℝ) < p := lt_trans zero_lt_one (prime_real_one_lt p)
  cases k using WithBot.recBotCoe with
  | bot => simp [clippedExponent]
  | coe z =>
    simp only [clippedExponent, norm_mul, Padic.norm_p_zpow, norm_diagEntry_coe,
      ← zpow_add₀ hp.ne']
    rw [show -m + z = z - m by ring]
    by_cases hz : 0 ≤ z - m
    · rw [max_eq_right (one_le_zpow₀ (prime_real_one_lt p).le hz),
        ← zpow_natCast (p : ℝ) ((z - m).toNat), Int.toNat_of_nonneg hz]
    · rw [max_eq_left (zpow_le_one_of_nonpos₀ (prime_real_one_lt p).le (le_of_not_ge hz)),
        Int.toNat_eq_zero.mpr (le_of_not_ge hz)]
      simp

/-- Multiplication by the field scalar p^m shifts singular exponents by -m.
The complete collection of these gamma values recovers the singular tuple. -/
theorem gamma_scaled_of_singularWitness {N : ℕ} (Z : FinMat p N) (k : DeltaN N)
    (hk : singularWitness p Z k) (m : ℤ) :
    (gamma p N ((p : ℚ_[p]) ^ m • Z) : ℝ) = (p : ℝ) ^ spectrumEnergy k m := by
  obtain ⟨B, C, rfl⟩ := hk
  let D : FinMat p N := Matrix.diagonal (fun j => diagEntry p (k.val j))
  have hd : Matrix.diagonal (fun j => (p : ℚ_[p]) ^ m * diagEntry p (k.val j)) =
      (p : ℚ_[p]) ^ m • D := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, Matrix.smul_apply]
    · simp [D, hij, Matrix.smul_apply]
  have he : (p : ℚ_[p]) ^ m • (rationalMatrix p B * D * rationalMatrix p C) =
      finiteAction p B C⁻¹
        (Matrix.diagonal (fun j => (p : ℚ_[p]) ^ m * diagEntry p (k.val j))) := by
    rw [finiteAction, inv_inv, hd, Matrix.mul_smul, Matrix.smul_mul]
  change (gamma p N ((p : ℚ_[p]) ^ m • (rationalMatrix p B * D * rationalMatrix p C)) : ℝ) = _
  rw [he, gamma_finiteAction, gamma_diagonal]
  simp only [NNReal.coe_prod, NNReal.coe_max, NNReal.coe_one, coe_nnnorm,
    max_one_norm_scaled_diagEntry]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

/-- The uniqueness assertion of Lemma 1.3 in every finite dimension,
including zero matrices and tuples with bottom entries. -/
theorem singularNumbers_unique {N : ℕ} (Z : FinMat p N) (k l : DeltaN N)
    (hk : singularWitness p Z k) (hl : singularWitness p Z l) : k = l := by
  apply spectrum_eq_of_energy_eq
  intro m
  apply (pow_right_strictMono₀ (prime_real_one_lt p)).injective
  exact (gamma_scaled_of_singularWitness p Z k hk m).symm.trans
    (gamma_scaled_of_singularWitness p Z l hl m)

end PadicHua
