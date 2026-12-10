module

public import LeanPadic.Corner.RectGamma
public import LeanPadic.Corner.RadialWeights

/-! Algebra for adding a column to a rectangular diagonal matrix. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical BigOperators NNReal ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

def appendColumn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ_[p])
    (u : Fin m → ℚ_[p]) : Matrix (Fin m) (Fin (n + 1)) ℚ_[p] :=
  fun i j => Fin.lastCases (u i) (A i) j

@[simp] theorem appendColumn_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ_[p])
    (u : Fin m → ℚ_[p]) (i : Fin m) (j : Fin n) :
    appendColumn p A u i j.castSucc = A i j := by simp [appendColumn]

@[simp] theorem appendColumn_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ_[p])
    (u : Fin m → ℚ_[p]) (i : Fin m) :
    appendColumn p A u i (Fin.last n) = u i := by simp [appendColumn]

/-- This definition fixes the original columns and uses the final column for `u`. -/
def diagonalColumn {m n : ℕ} (d u : Fin m → ℚ_[p]) :
    Matrix (Fin m) (Fin (n + 1)) ℚ_[p] :=
  appendColumn p (fun (i : Fin m) (j : Fin n) => if i.val = j.val then d i else 0) u

@[simp] theorem diagonalColumn_castSucc {m n : ℕ} (d u : Fin m → ℚ_[p])
    (i : Fin m) (j : Fin n) :
    diagonalColumn p (n := n) d u i j.castSucc = if i.val = j.val then d i else 0 := by
  simp [diagonalColumn, appendColumn]

@[simp] theorem diagonalColumn_last {m n : ℕ} (d u : Fin m → ℚ_[p]) (i : Fin m) :
    diagonalColumn p (n := n) d u i (Fin.last n) = u i := by simp [diagonalColumn, appendColumn]

/-- Row and column weighting gives the sharp upper bound once each added
coordinate is bounded by its row scale times `b`. -/
theorem rectGamma_diagonalColumn_le {m n : ℕ} (d u : Fin m → ℚ_[p])
    (b : ℝ≥0) (hb : 1 ≤ b) (hu : ∀ i, ‖u i‖₊ ≤ max 1 ‖d i‖₊ * b) :
    rectGamma p (diagonalColumn p (n := n) d u) ≤ (∏ i, max 1 ‖d i‖₊) * b := by
  let a : Fin m → ℝ≥0 := fun i => max 1 ‖d i‖₊
  let c : Fin (n + 1) → ℝ≥0 := Fin.lastCases b (fun _ => 1)
  have hc : ∀ j, 1 ≤ c j := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [c, hb]
  have hprod : (∏ j, c j) = b := by simp [c, Fin.prod_univ_castSucc]
  have h := rectGamma_le_row_col_prod p (diagonalColumn p (n := n) d u) a c
    (fun i => le_max_left _ _) hc (by
      intro i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [a, c] using hu i
      · simp only [diagonalColumn_castSucc, c, Fin.lastCases_castSucc, mul_one]
        by_cases h : i.val = j.val
        · simp only [h, ite_true]
          exact le_max_right _ _
        · simp [h, a])
  rwa [hprod] at h

/-- Expanding along the last row of an upper triangular border. -/
theorem det_border_last_row {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ_[p])
    (hM : ∀ j : Fin r, M (Fin.last r) j.castSucc = 0) :
    M.det = M (Fin.last r) (Fin.last r) * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row M (Fin.last r), Fin.sum_univ_castSucc]
  simp only [hM, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.val_last,
    Fin.succAbove_last]
  have hsign : (-1 : ℚ_[p]) ^ (r + r) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  rw [hsign, one_mul]

/-- A selected principal diagonal minor, with the new coordinate at its corner. -/
theorem diagonalColumn_selected_minor {m n r : ℕ} (hmn : m ≤ n)
    (d u : Fin m → ℚ_[p]) (i : Fin m) (f : Fin r → Fin m)
    (hf : Function.Injective f) (hfi : ∀ j, f j ≠ i) :
    let rows : Fin (r + 1) → Fin m := Fin.lastCases i f
    let cols : Fin (r + 1) → Fin (n + 1) :=
      Fin.lastCases (Fin.last n) (fun j => (Fin.castLE hmn (f j)).castSucc)
    ((diagonalColumn p (n := n) d u).submatrix rows cols).det = u i * ∏ j, d (f j) := by
  dsimp only
  rw [det_border_last_row p _ (by
    intro j
    simp only [Matrix.submatrix_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      diagonalColumn_castSucc, Fin.val_castLE]
    simp [show i.val ≠ (f j).val from fun h => hfi j (Fin.ext h.symm)])]
  simp only [Matrix.submatrix_apply, Fin.lastCases_last, diagonalColumn_last]
  congr 1
  have hdiag : (((diagonalColumn p (n := n) d u).submatrix (Fin.lastCases i f)
      (Fin.lastCases (Fin.last n) (fun j => (Fin.castLE hmn (f j)).castSucc))).submatrix
      Fin.castSucc Fin.castSucc) = Matrix.diagonal (fun j => d (f j)) := by
    ext j k
    simp only [Matrix.submatrix_apply, Fin.lastCases_castSucc, diagonalColumn_castSucc,
      Fin.val_castLE, Matrix.diagonal_apply]
    have h : (f j).val = (f k).val ↔ j = k := ⟨fun h => hf (Fin.ext h), fun h => by rw [h]⟩
    simp only [h]
  rw [hdiag, Matrix.det_diagonal]

/-- Every chosen principal product survives in the rectangular diagonal block. -/
theorem diagonalColumn_principal_product_le {m n : ℕ} (hmn : m ≤ n)
    (d u : Fin m → ℚ_[p]) (s : Finset (Fin m)) :
    (∏ j ∈ s, ‖d j‖₊) ≤ rectGamma p (diagonalColumn p (n := n) d u) := by
  let r : Fin (min m (n + 1) + 1) := ⟨s.card, by
    have := s.card_le_univ
    simp only [Fintype.card_fin] at this
    omega⟩
  let f : Fin r.val → Fin m := s.orderEmbOfFin rfl
  have hf : Function.Injective f := (s.orderEmbOfFin rfl).injective
  have himage : Finset.univ.image f = s := s.image_orderEmbOfFin_univ rfl
  have hprod : (∏ j ∈ s, ‖d j‖₊) = ∏ j : Fin r.val, ‖d (f j)‖₊ := by
    rw [← himage]
    exact Finset.prod_image (fun _ _ _ _ h => hf h)
  have h := minor_nnnorm_le_rectGamma p (diagonalColumn p (n := n) d u) r f
    (fun j => (Fin.castLE hmn (f j)).castSucc)
  have hdiag : (diagonalColumn p (n := n) d u).submatrix f
      (fun j => (Fin.castLE hmn (f j)).castSucc) = Matrix.diagonal (fun j => d (f j)) := by
    ext j k
    simp only [Matrix.submatrix_apply, diagonalColumn_castSucc, Fin.val_castLE,
      Matrix.diagonal_apply]
    have hh : (f j).val = (f k).val ↔ j = k := ⟨fun h => hf (Fin.ext h), fun h => by rw [h]⟩
    simp only [hh]
  rw [hdiag, Matrix.det_diagonal, nnnorm_prod] at h
  rwa [hprod]

/-- The product of all diagonal norms above one is already present before the
new column is added. -/
theorem diagonalColumn_base_le {m n : ℕ} (hmn : m ≤ n) (d u : Fin m → ℚ_[p]) :
    (∏ j, max 1 ‖d j‖₊) ≤ rectGamma p (diagonalColumn p (n := n) d u) := by
  let s := Finset.univ.filter (fun j => 1 < ‖d j‖₊)
  have h := diagonalColumn_principal_product_le p hmn d u s
  have hprod : (∏ j ∈ s, ‖d j‖₊) = ∏ j, max 1 ‖d j‖₊ := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j hj
    by_cases h : 1 < ‖d j‖₊
    · simp [h, max_eq_right h.le]
    · simp [h, max_eq_left (le_of_not_gt h)]
  rwa [hprod] at h

/-- Selecting the added column instead of diagonal coordinate `i` gives its
norm times every other diagonal factor above one. -/
theorem diagonalColumn_coordinate_le {m n : ℕ} (hmn : m ≤ n)
    (d u : Fin m → ℚ_[p]) (i : Fin m) :
    ‖u i‖₊ * (∏ j ∈ Finset.univ.erase i, max 1 ‖d j‖₊) ≤
      rectGamma p (diagonalColumn p (n := n) d u) := by
  let s := (Finset.univ.erase i).filter (fun j => 1 < ‖d j‖₊)
  have his : i ∉ s := by simp [s]
  have hcard : s.card < m := by
    have hsub : s ⊆ Finset.univ.erase i := Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub
    have hm := i.isLt
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin] at hc
    omega
  let r : Fin (min m (n + 1) + 1) := ⟨s.card + 1, by omega⟩
  let f : Fin s.card → Fin m := s.orderEmbOfFin rfl
  have hf : Function.Injective f := (s.orderEmbOfFin rfl).injective
  have hfi : ∀ j, f j ≠ i := by
    intro j h
    have hj : f j ∈ s := by
      rw [← s.image_orderEmbOfFin_univ rfl]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact his (h ▸ hj)
  have h := minor_nnnorm_le_rectGamma p (diagonalColumn p (n := n) d u) r
    (Fin.lastCases i f)
    (Fin.lastCases (Fin.last n) (fun j => (Fin.castLE hmn (f j)).castSucc))
  rw [diagonalColumn_selected_minor p hmn d u i f hf hfi, nnnorm_mul, nnnorm_prod] at h
  have himage : Finset.univ.image f = s := s.image_orderEmbOfFin_univ rfl
  have hprod : (∏ j : Fin s.card, ‖d (f j)‖₊) =
      ∏ j ∈ Finset.univ.erase i, max 1 ‖d j‖₊ := by
    calc
      _ = ∏ j ∈ s, ‖d j‖₊ := by
        conv_rhs => rw [← himage]
        exact (Finset.prod_image (f := fun j => ‖d j‖₊) (fun _ _ _ _ h => hf h)).symm
      _ = _ := by
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro j hj
        by_cases h : 1 < ‖d j‖₊
        · simp [h, max_eq_right h.le]
        · simp [h, max_eq_left (le_of_not_gt h)]
  rwa [hprod] at h

/-- Exact all-minors formula after adjoining a vector to a rectangular diagonal. -/
theorem rectGamma_diagonalColumn {m n : ℕ} (hmn : m ≤ n) (d u : Fin m → ℚ_[p]) :
    rectGamma p (diagonalColumn p (n := n) d u) =
      (∏ i, max 1 ‖d i‖₊) * max 1 (Finset.univ.sup fun i => ‖u i‖₊ / max 1 ‖d i‖₊) := by
  let a : Fin m → ℝ≥0 := fun i => max 1 ‖d i‖₊
  let P := ∏ i, a i
  let b := max 1 (Finset.univ.sup fun i => ‖u i‖₊ / a i)
  have ha (i : Fin m) : 0 < a i := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hP : 0 < P := Finset.prod_pos (fun i _ => ha i)
  have hb : 1 ≤ b := le_max_left _ _
  apply le_antisymm
  · apply rectGamma_diagonalColumn_le p d u b hb
    intro i
    have h : ‖u i‖₊ / a i ≤ b :=
      (Finset.le_sup (f := fun i => ‖u i‖₊ / a i) (Finset.mem_univ i)).trans (le_max_right _ _)
    exact (div_le_iff₀ (ha i)).mp h |>.trans_eq (mul_comm _ _)
  · change P * b ≤ _
    rw [mul_comm P b]
    apply (le_div_iff₀ hP).mp
    apply max_le
    · exact (le_div_iff₀ hP).mpr (by
        simpa [P, a] using diagonalColumn_base_le p hmn d u)
    · apply Finset.sup_le
      intro i hi
      apply (le_div_iff₀ hP).mpr
      have h := diagonalColumn_coordinate_le p hmn d u i
      have hprod : a i * (∏ j ∈ Finset.univ.erase i, a j) = P :=
        Finset.mul_prod_erase _ _ (Finset.mem_univ i)
      calc
        (‖u i‖₊ / a i) * P = ‖u i‖₊ * ∏ j ∈ Finset.univ.erase i, a j := by
          rw [← hprod]
          field_simp [(ha i).ne']
        _ ≤ _ := h

/-- The exact diagonal fiber formula in the real norm used by radial integration. -/
theorem rectGamma_diagonalColumn_real {m n : ℕ} (hmn : m ≤ n)
    (d u : Fin m → ℚ_[p]) :
    (rectGamma p (diagonalColumn p (n := n) d u) : ℝ) =
      (∏ i, max 1 ‖d i‖) * max 1 ‖fun i => u i / radialFieldClamp p (d i)‖ := by
  have hnorm : (Finset.univ.sup fun i => ‖u i‖₊ / max 1 ‖d i‖₊) =
      ‖fun i => u i / radialFieldClamp p (d i)‖₊ := by
    rw [Pi.nnnorm_def]
    congr 1
    funext i
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_max, NNReal.coe_one, coe_nnnorm,
      norm_div_radialFieldClamp]
  rw [rectGamma_diagonalColumn p hmn, hnorm]
  simp only [NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_max, NNReal.coe_one, coe_nnnorm]

/-- Rectangular diagonal gamma has the same product as square diagonal gamma. -/
theorem rectGamma_rectangular_diagonal {m n : ℕ} (hmn : m ≤ n) (d : Fin m → ℚ_[p]) :
    rectGamma p (fun (i : Fin m) (j : Fin n) => if i.val = j.val then d i else 0) =
      ∏ i, max 1 ‖d i‖₊ := by
  apply le_antisymm
  · have h := rectGamma_le_row_col_prod p
      (fun (i : Fin m) (j : Fin n) => if i.val = j.val then d i else 0)
      (fun i => max 1 ‖d i‖₊) (fun _ => 1) (fun i => le_max_left _ _) (fun _ => le_rfl)
      (by
        intro i j
        split
        · simp
        · simp)
    simpa using h
  · rw [← gamma_diagonal p d]
    apply (gamma_le_iff p _ _).mpr
    intro r f g
    have h := minor_nnnorm_le_rectGamma p
      (fun (i : Fin m) (j : Fin n) => if i.val = j.val then d i else 0)
      ⟨r.val, by have := r.isLt; omega⟩ f (fun j => (g j).castLE hmn)
    have hM : (Matrix.diagonal d).submatrix f g =
        Matrix.submatrix (fun (i : Fin m) (j : Fin n) => if i.val = j.val then d i else 0)
          f (fun j => (g j).castLE hmn) := by
      ext i j
      change (if f i = g j then d (f i) else 0) =
        if (f i).val = (g j).val then d (f i) else 0
      simp only [Fin.val_inj]
    rwa [← hM] at h

/-- The genuine fiber integral for a rectangular diagonal matrix. -/
theorem diagonalColumn_lintegral {m n : ℕ} (hmn : m ≤ n) (d : Fin m → ℚ_[p])
    (t : ℝ) (ht : (m : ℝ) < t) :
    (∫⁻ u : Fin m → ℚ_[p],
      ENNReal.ofReal ((rectGamma p (diagonalColumn p (n := n) d u) : ℝ) ^ (-t))
      ∂Measure.pi (fun _ : Fin m => scalarHaar p)) =
      ENNReal.ofReal ((∏ i, max 1 ‖d i‖) ^ (1 - t)) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ ((m : ℝ) - t))) := by
  let P : ℝ := ∏ i, max 1 ‖d i‖
  have hP : 0 < P := Finset.prod_pos (fun i _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hweight (u : Fin m → ℚ_[p]) :
      ENNReal.ofReal ((rectGamma p (diagonalColumn p (n := n) d u) : ℝ) ^ (-t)) =
        ENNReal.ofReal (P ^ (-t)) *
          ENNReal.ofReal ((max 1 ‖fun i => u i / radialFieldClamp p (d i)‖ : ℝ) ^ (-t)) := by
    rw [rectGamma_diagonalColumn_real p hmn, Real.mul_rpow hP.le (by positivity)]
    exact ENNReal.ofReal_mul (Real.rpow_nonneg hP.le _)
  simp_rw [hweight]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    weighted_radial_lintegral_eq p m t ht _ (fun i => radialFieldClamp_ne_zero p (d i))]
  have hc : (∏ i, ‖radialFieldClamp p (d i)‖) = P := by
    simp only [norm_radialFieldClamp]
    rfl
  rw [hc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hP.le _)]
  congr 2
  rw [show 1 - t = -t + 1 by ring, Real.rpow_add hP, Real.rpow_one]

end PadicHua
