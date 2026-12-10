module

public import LeanPadic.Singular.Existence
public import LeanPadic.Singular.Scaling
public import LeanPadic.Infinite.Transpose

/-! Rectangular integral changes of basis, with at least as many columns as
rows. The diagonal is not sorted or normalized to prime powers. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
open scoped Classical BigOperators
namespace PadicHua

def rectDiagonal {R : Type*} [Zero R] {m n : ℕ} (d : Fin m → R) :
    Matrix (Fin m) (Fin n) R := fun i j => if i.val = j.val then d i else 0

theorem exists_rectangular_diagonal_bases (p : ℕ) [Fact p.Prime]
    (m n : ℕ) (hmn : m ≤ n)
    (F : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) :
    ∃ (bD : Basis (Fin n) ℤ_[p] (Fin n → ℤ_[p]))
      (bT : Basis (Fin m) ℤ_[p] (Fin m → ℤ_[p])) (d : Fin m → ℤ_[p]),
      LinearMap.toMatrix bD bT F = rectDiagonal (n := n) d := by
  let b := Pi.basisFun ℤ_[p] (Fin m)
  let b0 := Pi.basisFun ℤ_[p] (Fin n)
  obtain ⟨r, snf⟩ := (LinearMap.range F).smithNormalForm b
  obtain ⟨t, bK⟩ := (LinearMap.ker F).basisOfPid b0
  have : Module.Free ℤ_[p] (LinearMap.range F) := Module.Free.of_basis snf.bN
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let e := kernelRangeEquiv F s hs
  let bD0 := (bK.prod snf.bN).map e
  let q0 : (Fin t ⊕ Fin r) ≃ Fin n := bD0.indexEquiv b0
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin r => q0 (Sum.inr i)) (fun i => (snf.f i).castLE hmn)
    (q0.injective.comp Sum.inr_injective) ((Fin.castLE_injective hmn).comp snf.f.injective)
  let bD := bD0.reindex (q0.trans q)
  let d := Function.extend snf.f snf.a (fun _ : Fin m => (0 : ℤ_[p]))
  refine ⟨bD, snf.bM, d, ?_⟩
  apply Matrix.ext
  intro i j
  obtain ⟨a, rfl⟩ := (q0.trans q).surjective j
  cases a with
  | inl x =>
    have hF : F (bD ((q0.trans q) (Sum.inl x))) = 0 := by
      simp [bD, bD0, e, kernelRangeEquiv]
    rw [LinearMap.toMatrix_apply, hF]
    simp only [map_zero]
    unfold rectDiagonal
    by_cases hij : i.val = ((q0.trans q) (Sum.inl x)).val
    · rw [ite_eq_left hij]
      symm
      have hnot : ¬ ∃ y, snf.f y = i := by
        rintro ⟨y, hy⟩
        have heq : q (q0 (Sum.inl x)) = q (q0 (Sum.inr y)) := by
          apply Fin.ext
          calc
            _ = i.val := hij.symm
            _ = (snf.f y).val := congrArg Fin.val hy.symm
            _ = _ := congrArg (fun z : Fin n => z.val) (hq y).symm
        cases q0.injective (q.injective heq)
      exact Function.extend_apply' _ _ _ hnot
    · simp only [Equiv.trans_apply] at hij
      simp [Equiv.trans_apply, hij]
  | inr x =>
    have hF : F (bD ((q0.trans q) (Sum.inr x))) = snf.a x • snf.bM (snf.f x) := by
      have h := congrArg Subtype.val (LinearMap.congr_fun hs (snf.bN x))
      change F (s (snf.bN x)) = (snf.bN x : Fin m → ℤ_[p]) at h
      rw [snf.snf x] at h
      simpa [bD, bD0, e, kernelRangeEquiv] using h
    rw [LinearMap.toMatrix_apply, hF]
    by_cases hi : i = snf.f x
    · subst i
      simp [rectDiagonal, Equiv.trans_apply, hq, d, snf.f.injective.extend_apply]
    · have hv : i.val ≠ (snf.f x).val := fun h => hi (Fin.ext h)
      simp [rectDiagonal, Equiv.trans_apply, hq, hi, hv]

theorem exists_integral_rectangular_diagonal_decomposition (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ_[p]) :
    ∃ (B : IntegralGL p m) (C : IntegralGL p n) (d : Fin m → ℤ_[p]),
      A = B.val * rectDiagonal (n := n) d * C.val := by
  let bD0 := Pi.basisFun ℤ_[p] (Fin n)
  let bT0 := Pi.basisFun ℤ_[p] (Fin m)
  let F := Matrix.toLin' A
  obtain ⟨bD, bT, d, hd⟩ := exists_rectangular_diagonal_bases p m n hmn F
  let B : IntegralGL p m := ⟨bT0.toMatrix bT, bT.toMatrix bT0,
    bT0.toMatrix_mul_toMatrix_flip bT, bT.toMatrix_mul_toMatrix_flip bT0⟩
  let C : IntegralGL p n := ⟨bD.toMatrix bD0, bD0.toMatrix bD,
    bD.toMatrix_mul_toMatrix_flip bD0, bD0.toMatrix_mul_toMatrix_flip bD⟩
  refine ⟨B, C, d, ?_⟩
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bD0 bD bT0 bT F
  rw [hd] at h
  have hF : LinearMap.toMatrix bD0 bT0 F = A := by
    change LinearMap.toMatrix (Pi.basisFun ℤ_[p] (Fin n))
      (Pi.basisFun ℤ_[p] (Fin m)) (Matrix.toLin' A) = A
    apply Matrix.ext
    intro i j
    simp [LinearMap.toMatrix_apply, Matrix.toLin'_apply]
  rw [hF] at h
  exact h.symm

theorem exists_rectangular_pow_mul_norm_le_one (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℚ_[p]) :
    ∃ a : ℕ, ∀ i j, ‖(p : ℚ_[p]) ^ a * Z i j‖ ≤ 1 := by
  let a : ℕ := Finset.univ.sup (fun i : Fin m =>
    Finset.univ.sup (fun j : Fin n => (-(Z i j).valuation).toNat))
  refine ⟨a, ?_⟩
  intro i j
  by_cases hz : Z i j = 0
  · simp [hz]
  · have ha : (-(Z i j).valuation).toNat ≤ a :=
      Finset.le_sup_of_le (Finset.mem_univ i)
        (Finset.le_sup (f := fun j : Fin n => (-(Z i j).valuation).toNat) (Finset.mem_univ j))
    have hv : -(Z i j).valuation ≤ (a : ℤ) :=
      (Int.self_le_toNat _).trans (Int.ofNat_le.mpr ha)
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hz, ← zpow_add₀ hp]
    apply zpow_le_one_of_nonpos₀ hp1
    omega

/-- A genuine rectangular field matrix has integral invertible row/column
factors and an unsorted field-valued diagonal. No full-rank premise is needed. -/
theorem exists_field_rectangular_diagonal_decomposition (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (hmn : m ≤ n) (Z : Matrix (Fin m) (Fin n) ℚ_[p]) :
    ∃ (B : IntegralGL p m) (C : IntegralGL p n) (d : Fin m → ℚ_[p]),
      Z = rationalMatrix p B * rectDiagonal (n := n) d * rationalMatrix p C := by
  obtain ⟨a, ha⟩ := exists_rectangular_pow_mul_norm_le_one p Z
  let A : Matrix (Fin m) (Fin n) ℤ_[p] := fun i j => ⟨(p : ℚ_[p]) ^ a * Z i j, ha i j⟩
  have hA : A.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) = (p : ℚ_[p]) ^ a • Z := rfl
  have hZ : Z = (p : ℚ_[p]) ^ (-(a : ℤ)) • A.map PadicInt.Coe.ringHom := by
    rw [hA, zpow_neg, zpow_natCast, inv_smul_smul₀]
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨B, C, d, hd⟩ := exists_integral_rectangular_diagonal_decomposition p hmn A
  refine ⟨B, C, fun j => (p : ℚ_[p]) ^ (-(a : ℤ)) * (d j : ℚ_[p]), ?_⟩
  rw [hZ, hd, Matrix.map_mul, Matrix.map_mul]
  change (p : ℚ_[p]) ^ (-(a : ℤ)) •
    (rationalMatrix p B * (rectDiagonal (n := n) d).map PadicInt.Coe.ringHom *
      rationalMatrix p C) = _
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 1
  congr 1
  apply Matrix.ext
  intro i j
  by_cases hij : i.val = j.val <;> simp [rectDiagonal, hij]

/-- Every rectangular matrix has diagonal integral basis changes. For a tall
matrix, the rows beyond the last possible diagonal entry are explicitly zero. -/
theorem exists_supported_rectangular_diagonal_decomposition (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℚ_[p]) :
    ∃ (B : IntegralGL p m) (C : IntegralGL p n) (d : Fin m → ℚ_[p]),
      (∀ i, n ≤ i.val → d i = 0) ∧
        Z = rationalMatrix p B * rectDiagonal (n := n) d * rationalMatrix p C := by
  by_cases hmn : m ≤ n
  · obtain ⟨B, C, d, hd⟩ := exists_field_rectangular_diagonal_decomposition p hmn Z
    refine ⟨B, C, d, ?_, hd⟩
    intro i hi
    have := i.isLt
    omega
  · have hnm : n ≤ m := le_of_not_ge hmn
    obtain ⟨B, C, d, hd⟩ := exists_field_rectangular_diagonal_decomposition p hnm Z.transpose
    let d' : Fin m → ℚ_[p] := fun i => if h : i.val < n then d ⟨i.val, h⟩ else 0
    refine ⟨transposeIntegralGL p C, transposeIntegralGL p B, d', ?_, ?_⟩
    · intro i hi
      simp [d', Nat.not_lt.mpr hi]
    · have ht : (rectDiagonal (n := m) d).transpose = rectDiagonal (n := n) d' := by
        apply Matrix.ext
        intro i j
        by_cases hij : i.val = j.val
        · have hi : i.val < n := hij ▸ j.isLt
          have he : (⟨i.val, hi⟩ : Fin n) = j := Fin.ext hij
          change (if j.val = i.val then d j else 0) =
            (if i.val = j.val then d' i else 0)
          rw [ite_eq_left hij.symm, ite_eq_left hij]
          change d j = if h : i.val < n then d ⟨i.val, h⟩ else 0
          rw [dite_eq_left hi, he]
        · change (if j.val = i.val then d j else 0) =
            (if i.val = j.val then d' i else 0)
          rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]
      have h := congrArg Matrix.transpose hd
      rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul, ht] at h
      change Z = (rationalMatrix p C).transpose * rectDiagonal d' *
        (rationalMatrix p B).transpose
      simpa only [Matrix.mul_assoc] using h

end PadicHua
