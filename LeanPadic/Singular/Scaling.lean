module

public import LeanPadic.Conventions

/-! Clearing finitely many p-adic denominators by a common power of p. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- A nonnegative power of p makes every entry of a finite matrix integral. -/
theorem exists_pow_mul_norm_le_one {N : ℕ} (Z : FinMat p N) :
    ∃ m : ℕ, ∀ i j, ‖(p : ℚ_[p]) ^ m * Z i j‖ ≤ 1 := by
  let m : ℕ := Finset.univ.sup (fun i : Fin N =>
    Finset.univ.sup (fun j : Fin N => (- (Z i j).valuation).toNat))
  refine ⟨m, ?_⟩
  intro i j
  by_cases hz : Z i j = 0
  · simp [hz]
  · have hm : (-(Z i j).valuation).toNat ≤ m := by
      exact Finset.le_sup_of_le (Finset.mem_univ i)
        (Finset.le_sup (f := fun j : Fin N => (- (Z i j).valuation).toNat) (Finset.mem_univ j))
    have hval : -(Z i j).valuation ≤ (m : ℤ) :=
      (Int.self_le_toNat _).trans (Int.ofNat_le.mpr hm)
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hz, ← zpow_add₀ hp]
    apply zpow_le_one_of_nonpos₀ hp1
    omega

/-- A finite field matrix is a common inverse p-power times an integral matrix. -/
theorem exists_integral_scaling {N : ℕ} (Z : FinMat p N) :
    ∃ (m : ℕ) (A : Matrix (Fin N) (Fin N) ℤ_[p]),
      PadicInt.Coe.ringHom.mapMatrix A = (p : ℚ_[p]) ^ m • Z ∧
      Z = (p : ℚ_[p]) ^ (-(m : ℤ)) • PadicInt.Coe.ringHom.mapMatrix A := by
  obtain ⟨m, hm⟩ := exists_pow_mul_norm_le_one p Z
  let A : Matrix (Fin N) (Fin N) ℤ_[p] := fun i j => ⟨(p : ℚ_[p]) ^ m * Z i j, hm i j⟩
  refine ⟨m, A, rfl, ?_⟩
  change Z = (p : ℚ_[p]) ^ (-(m : ℤ)) • ((p : ℚ_[p]) ^ m • Z)
  rw [zpow_neg, zpow_natCast, inv_smul_smul₀]
  exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

end PadicHua
