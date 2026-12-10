module

public import LeanPadic.Corner.ColumnTransport

/-! Row/column coordinate identities for the final square-corner fiber. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical BigOperators NNReal ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

def appendRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ_[p])
    (u : Fin n → ℚ_[p]) : Matrix (Fin (m + 1)) (Fin n) ℚ_[p] :=
  (appendColumn p A.transpose u).transpose

@[simp] theorem appendRow_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ_[p])
    (u : Fin n → ℚ_[p]) (i : Fin m) (j : Fin n) :
    appendRow p A u i.castSucc j = A i j := by simp [appendRow, Matrix.transpose_apply]

@[simp] theorem appendRow_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ_[p])
    (u : Fin n → ℚ_[p]) (j : Fin n) :
    appendRow p A u (Fin.last m) j = u j := by simp [appendRow, Matrix.transpose_apply]

theorem appendCorner_eq_appendRow_appendColumn {N : ℕ} (A : FinMat p N)
    (r : Fin (N + 1) → ℚ_[p]) (c : Fin N → ℚ_[p]) :
    appendCorner p A (r, c) = appendRow p (appendColumn p A c) r := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem rectGamma_appendRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ_[p])
    (u : Fin n → ℚ_[p]) :
    rectGamma p (appendRow p A u) = rectGamma p (appendColumn p A.transpose u) := by
  exact rectGamma_transpose p _

/-- The corresponding row integral is the column integral after transposition. -/
theorem appendRow_lintegral {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ_[p]) (t : ℝ) (ht : (n : ℝ) < t) :
    (∫⁻ u : Fin n → ℚ_[p], ENNReal.ofReal
      ((rectGamma p (appendRow p A u) : ℝ) ^ (-t))
      ∂Measure.pi (fun _ : Fin n => scalarHaar p)) =
      ENNReal.ofReal ((rectGamma p A : ℝ) ^ (1 - t)) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ ((n : ℝ) - t))) := by
  simpa only [appendRow, rectGamma_transpose] using appendColumn_lintegral_all p A.transpose t ht

end PadicHua
