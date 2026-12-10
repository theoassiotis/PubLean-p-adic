module

public import LeanPadic.Haar.GammaInvariance

/-! The all-minors gamma of a diagonal matrix, supporting the representation
compatibility with Definition 1.4 of arXiv:2009.04762v2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The determinant of an integral matrix remains integral. -/
theorem det_nnnorm_le_one_of_integral {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ_[p])
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖₊ ≤ 1 := by
  let A' : Matrix (Fin r) (Fin r) ℤ_[p] := fun i j => ⟨A i j, hA i j⟩
  have h : (A'.det : ℚ_[p]) = A.det := PadicInt.Coe.ringHom.map_det A'
  change ‖A.det‖ ≤ (1 : ℝ)
  rw [← h]
  exact A'.det.property

/-- A diagonal minor is bounded by the product of the selected row norms. -/
theorem diagonal_minor_nnnorm_le {N r : ℕ} (d : Fin N → ℚ_[p])
    (f g : Fin r → Fin N) :
    ‖((Matrix.diagonal d).submatrix f g).det‖₊ ≤ ∏ i, ‖d (f i)‖₊ := by
  let E : Matrix (Fin r) (Fin r) ℚ_[p] := fun i j => if f i = g j then 1 else 0
  have h : (Matrix.diagonal d).submatrix f g =
      Matrix.of (fun i j => d (f i) * E i j) := by
    ext i j
    by_cases hij : f i = g j <;> simp [E, hij]
  rw [h, Matrix.det_mul_column, nnnorm_mul, nnnorm_prod]
  apply mul_le_of_le_one_right (zero_le)
  apply det_nnnorm_le_one_of_integral p E
  intro i j
  dsimp [E]
  split <;> simp

/-- The product over an injective choice of entries is bounded by the product
of all entries after replacing factors below one by one. -/
theorem prod_nnnorm_le_prod_max {N r : ℕ} (d : Fin N → ℚ_[p])
    (f : Fin r → Fin N) (hf : Function.Injective f) :
    (∏ i, ‖d (f i)‖₊) ≤ ∏ j, max 1 ‖d j‖₊ := by
  calc
    _ ≤ ∏ i, max 1 ‖d (f i)‖₊ := Finset.prod_le_prod (fun i _ => le_max_right _ _)
    _ = ∏ j ∈ Finset.univ.image f, max 1 ‖d j‖₊ :=
      (Finset.prod_image (s := Finset.univ) (f := fun j => max 1 ‖d j‖₊)
        (fun _ _ _ _ h => hf h)).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      (fun j _ _ => le_max_left _ _)

/-- Upper bound on every diagonal minor, including repeated row indices. -/
theorem diagonal_minor_nnnorm_le_prod_max {N r : ℕ} (d : Fin N → ℚ_[p])
    (f g : Fin r → Fin N) :
    ‖((Matrix.diagonal d).submatrix f g).det‖₊ ≤ ∏ j, max 1 ‖d j‖₊ := by
  by_cases hf : Function.Injective f
  · exact (diagonal_minor_nnnorm_le p d f g).trans (prod_nnnorm_le_prod_max p d f hf)
  · have hrep : ∃ i j, i ≠ j ∧ f i = f j := by
      simpa only [Function.Injective, not_forall, exists_prop, and_comm] using hf
    obtain ⟨i, j, hij, hfj⟩ := hrep
    have hzero : ((Matrix.diagonal d).submatrix f g).det = 0 := by
      apply Matrix.det_zero_of_row_eq hij
      funext k
      simp only [Matrix.submatrix_apply, hfj]
    rw [hzero, nnnorm_zero]
    exact zero_le

/-- The intrinsic gamma is bounded above by the diagonal product. -/
theorem gamma_diagonal_le {N : ℕ} (d : Fin N → ℚ_[p]) :
    gamma p N (Matrix.diagonal d) ≤ ∏ j, max 1 ‖d j‖₊ := by
  apply (gamma_le_iff p _ _).mpr
  intro r f g
  exact diagonal_minor_nnnorm_le_prod_max p d f g

/-- Each product over a chosen diagonal subset occurs as a principal minor. -/
theorem prod_subset_nnnorm_le_gamma_diagonal {N : ℕ} (d : Fin N → ℚ_[p])
    (s : Finset (Fin N)) : (∏ j ∈ s, ‖d j‖₊) ≤ gamma p N (Matrix.diagonal d) := by
  let r : Fin (N + 1) := ⟨s.card, Nat.lt_succ_of_le (by simpa using s.card_le_univ)⟩
  let f : Fin r.val → Fin N := s.orderEmbOfFin rfl
  have hf : Function.Injective f := (s.orderEmbOfFin rfl).injective
  have himage : Finset.univ.image f = s := s.image_orderEmbOfFin_univ rfl
  have hprod : (∏ j ∈ s, ‖d j‖₊) = ∏ i : Fin r.val, ‖d (f i)‖₊ := by
    rw [← himage]
    exact Finset.prod_image (fun _ _ _ _ h => hf h)
  have h := minor_nnnorm_le_gamma p (Matrix.diagonal d) r f f
  rw [Matrix.submatrix_diagonal d f hf, Matrix.det_diagonal, nnnorm_prod] at h
  rwa [hprod]

/-- The all-minors definition equals the product of diagonal norms above one. -/
theorem gamma_diagonal {N : ℕ} (d : Fin N → ℚ_[p]) :
    gamma p N (Matrix.diagonal d) = ∏ j, max 1 ‖d j‖₊ := by
  apply le_antisymm (gamma_diagonal_le p d)
  let s := Finset.univ.filter (fun j : Fin N => 1 < ‖d j‖₊)
  have h := prod_subset_nnnorm_le_gamma_diagonal p d s
  have hprod : (∏ j ∈ s, ‖d j‖₊) = ∏ j, max 1 ‖d j‖₊ := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j hj
    by_cases h : 1 < ‖d j‖₊
    · simp [h, max_eq_right h.le]
    · simp [h, max_eq_left (le_of_not_gt h)]
  rwa [hprod] at h

/-- The maximum convention agrees with the paper's positive-exponent product,
including the bottom exponent representing a zero diagonal entry. -/
theorem max_one_norm_diagEntry (k : Exponent) :
    max 1 ‖diagEntry p k‖ = if (0 : Exponent) < k then ‖diagEntry p k‖ else 1 := by
  cases k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have hp : 1 ≤ (p : ℝ) := by
      exact_mod_cast (Fact.out : p.Prime).one_lt.le
    simp only [norm_diagEntry_coe]
    have hkcoe : (0 : Exponent) < (k : Exponent) ↔ (0 : ℤ) < k := by
      exact WithBot.coe_lt_coe
    simp only [hkcoe]
    by_cases hk : 0 < k
    · rw [ite_eq_left hk, max_eq_right (one_le_zpow₀ hp hk.le)]
    · rw [ite_eq_right hk, max_eq_left (zpow_le_one_of_nonpos₀ hp (le_of_not_gt hk))]

/-- Gamma of the paper's diagonal parameter, as a real product. -/
theorem gamma_diagonal_parameter {N : ℕ} (k : DeltaN N) :
    (gamma p N (Matrix.diagonal (fun j => diagEntry p (k.val j))) : ℝ) =
      ∏ j : Fin N, if (0 : Exponent) < k.val j then ‖diagEntry p (k.val j)‖ else 1 := by
  rw [gamma_diagonal]
  simp only [NNReal.coe_prod, NNReal.coe_max, NNReal.coe_one, coe_nnnorm,
    max_one_norm_diagEntry]

/-- The intrinsic all-minors gamma agrees with Definition 1.4 whenever the
 singular decomposition witness is supplied. No existence of that
witness is assumed or asserted here. -/
theorem gammaMatchesDefinition14 (N : ℕ) (Z : FinMat p N) (k : DeltaN N)
    (hZ : singularWitness p Z k) :
    (gamma p N Z : ℝ) =
      ∏ j : Fin N, if (0 : Exponent) < k.val j then ‖diagEntry p (k.val j)‖ else 1 := by
  obtain ⟨B, C, rfl⟩ := hZ
  have h := gamma_finiteAction p B C⁻¹ (Matrix.diagonal (fun j => diagEntry p (k.val j)))
  simp only [finiteAction, inv_inv] at h
  rw [h]
  exact gamma_diagonal_parameter p k

end PadicHua
