module

public import LeanPadic.Haar.GammaInvariance

/-! Scalar and zero-dimensional cases of Lemma 1.3 of arXiv:2009.04762v2.
These are checked special cases, not the general matrix decomposition theorem. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Every field scalar is an integral unit times a power of p, with zero
represented by the bottom exponent. -/
theorem exists_unit_mul_diagEntry (x : ℚ_[p]) :
    ∃ (k : Exponent) (u : ℤ_[p]ˣ), x = (u : ℚ_[p]) * diagEntry p k := by
  by_cases hx : x = 0
  · exact ⟨⊥, 1, by simp [hx]⟩
  · have hu : ‖x * (p : ℚ_[p]) ^ (-x.valuation)‖ = 1 := by
      rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_p_zpow, neg_neg,
        ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
      simp
    refine ⟨((-x.valuation : ℤ) : Exponent), PadicInt.mkUnits hu, ?_⟩
    rw [PadicInt.mkUnits_eq]
    simp only [diagEntry, neg_neg]
    rw [mul_assoc, ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
    simp

/-- The exponent is determined by the norm, including the zero case. -/
theorem diagEntry_norm_injective : Function.Injective (fun k : Exponent => ‖diagEntry p k‖) := by
  intro k l h
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
  cases k using WithBot.recBotCoe with
  | bot =>
    cases l using WithBot.recBotCoe with
    | bot => rfl
    | coe l =>
      simp only [diagEntry_bot, norm_zero, norm_diagEntry_coe] at h
      exact False.elim ((zpow_pos hp l).ne' h.symm)
  | coe k =>
    cases l using WithBot.recBotCoe with
    | bot =>
      simp only [diagEntry_bot, norm_zero, norm_diagEntry_coe] at h
      exact False.elim ((zpow_pos hp k).ne' h)
    | coe l =>
      apply congrArg (fun n : ℤ => (n : Exponent))
      exact (zpow_right_inj₀ hp hp1).mp (by simpa only [norm_diagEntry_coe] using h)

/-- Integral invertible matrices have determinant norm one. -/
theorem norm_det_rationalMatrix {N : ℕ} (B : IntegralGL p N) :
    ‖(rationalMatrix p B).det‖ = 1 := by
  have h : (B.val.det : ℚ_[p]) = (rationalMatrix p B).det :=
    PadicInt.Coe.ringHom.map_det B.val
  rw [← h, PadicInt.norm_coe]
  exact PadicInt.norm_units (Units.map Matrix.detMonoidHom B)

/-- In dimension one, a decomposition witness determines its exponent norm. -/
theorem norm_eq_diagEntry_of_singularWitness_one (Z : FinMat p 1) (k : DeltaN 1)
    (hZ : singularWitness p Z k) : ‖Z 0 0‖ = ‖diagEntry p (k.val 0)‖ := by
  obtain ⟨B, C, hZ⟩ := hZ
  have hdet := congrArg Matrix.det hZ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  rw [← Matrix.det_fin_one Z, hdet, norm_mul, norm_mul,
    norm_det_rationalMatrix, norm_det_rationalMatrix]
  simp

/-- Lemma 1.3 in dimension zero. -/
theorem singularNumbersExistUnique_zero (Z : FinMat p 0) :
    ∃! k : DeltaN 0, singularWitness p Z k := by
  let k : DeltaN 0 := ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩
  refine ⟨k, ⟨1, 1, ?_⟩, ?_⟩
  · ext i
    exact Fin.elim0 i
  · intro l hl
    apply Subtype.ext
    funext i
    exact Fin.elim0 i

/-- Lemma 1.3 in dimension one, including a zero scalar. -/
theorem singularNumbersExistUnique_one (Z : FinMat p 1) :
    ∃! k : DeltaN 1, singularWitness p Z k := by
  obtain ⟨a, u, hu⟩ := exists_unit_mul_diagEntry p (Z 0 0)
  let k : DeltaN 1 := ⟨fun _ => a, by intro i j hij; exact le_rfl⟩
  let B : IntegralGL p 1 := Units.map (Matrix.scalar (Fin 1)).toMonoidHom u
  have hk : singularWitness p Z k := by
    refine ⟨B, 1, ?_⟩
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simpa [rationalMatrix, B, Matrix.mul_apply, k] using hu
  refine ⟨k, hk, ?_⟩
  intro l hl
  apply Subtype.ext
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  apply diagEntry_norm_injective p
  exact (norm_eq_diagEntry_of_singularWitness_one p Z l hl).symm.trans
    (norm_eq_diagEntry_of_singularWitness_one p Z k hk)

end PadicHua
