module

public import LeanPadic.Corner.RowTransport
public import LeanPadic.Corner.ConstantRatio

/-! Evaluation of the actual final-row/final-column Haar fiber. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical BigOperators NNReal ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Integrating the two added coordinate blocks decreases the gamma exponent
by two and contributes the two independently evaluated radial constants. -/
theorem cornerFiber_lintegral_gamma {N : ℕ} (A : FinMat p N) (t : ℝ)
    (ht : ((N + 1 : ℕ) : ℝ) < t) :
    (∫⁻ v : CornerFiber p N,
      ENNReal.ofReal ((gamma p (N + 1) (appendCorner p A v) : ℝ) ^ (-t))
      ∂cornerFiberHaar p N) =
      ENNReal.ofReal ((gamma p N A : ℝ) ^ (2 - t)) *
        ENNReal.ofReal (cornerRadialConstant p (N + 1) t) *
        ENNReal.ofReal (cornerRadialConstant p N (t - 1)) := by
  simp_rw [← rectGamma_square]
  have hf : Measurable (fun v : CornerFiber p N =>
      ENNReal.ofReal ((rectGamma p (appendCorner p A v) : ℝ) ^ (-t))) :=
    (measurable_rectGamma_rpow p (N + 1) (N + 1) (-t)).comp
      ((continuous_appendCorner p N).measurable.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ v : CornerFiber p N,
      ENNReal.ofReal ((rectGamma p (appendCorner p A v) : ℝ) ^ (-t))
      ∂(Measure.pi (fun _ : Fin (N + 1) => scalarHaar p)).prod
        (Measure.pi (fun _ : Fin N => scalarHaar p))) = _
  rw [lintegral_prod_symm _ hf.aemeasurable]
  have hrow (c : Fin N → ℚ_[p]) :
      (∫⁻ r : Fin (N + 1) → ℚ_[p],
        ENNReal.ofReal ((rectGamma p (appendCorner p A (r, c)) : ℝ) ^ (-t))
        ∂Measure.pi (fun _ : Fin (N + 1) => scalarHaar p)) =
      ENNReal.ofReal ((rectGamma p (appendColumn p A c) : ℝ) ^ (1 - t)) *
        ENNReal.ofReal (cornerRadialConstant p (N + 1) t) := by
    simp_rw [appendCorner_eq_appendRow_appendColumn]
    exact appendRow_lintegral p (appendColumn p A c) t ht
  simp_rw [hrow]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have ht' : (N : ℝ) < t - 1 := by push_cast at ht; linarith
  rw [show 1 - t = -(t - 1) by ring, appendColumn_lintegral_all p A (t - 1) ht']
  rw [show 1 - (t - 1) = 2 - t by ring]
  unfold cornerRadialConstant
  ac_rfl

/-- The evaluated normalized density fiber, pointwise at every fixed corner. -/
theorem cornerFiber_lintegral_huaDensity {s : ℝ} (hs : -1 < s) (N : ℕ) (A : FinMat p N) :
    (∫⁻ v : CornerFiber p N, huaDensity p s (N + 1) (appendCorner p A v)
      ∂cornerFiberHaar p N) = huaDensity p s N A := by
  have ht : ((N + 1 : ℕ) : ℝ) < s + 2 * N + 2 := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    push_cast
    linarith
  have hC : 0 ≤ huaConstant p s (N + 1) := (huaConstant_pos p hs _).le
  have hdensity (v : CornerFiber p N) : huaDensity p s (N + 1) (appendCorner p A v) =
      ENNReal.ofReal (huaConstant p s (N + 1)) *
        ENNReal.ofReal ((gamma p (N + 1) (appendCorner p A v) : ℝ) ^ (-(s + 2 * N + 2))) := by
    unfold huaDensity
    have hexp : -s - 2 * ((N + 1 : ℕ) : ℝ) = -(s + 2 * N + 2) := by
      push_cast
      ring
    rw [ENNReal.ofReal_mul hC, hexp]
  simp_rw [hdensity]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    cornerFiber_lintegral_gamma p A (s + 2 * N + 2) ht]
  have he : 2 - (s + 2 * (N : ℝ) + 2) = -s - 2 * N := by ring
  have ht' : s + 2 * (N : ℝ) + 2 - 1 = s + 2 * N + 1 := by ring
  rw [he, ht']
  have hratio := huaConstant_corner_ratio_ofReal p hs N
  calc
    _ = (ENNReal.ofReal (huaConstant p s (N + 1)) *
        ENNReal.ofReal (cornerRadialConstant p (N + 1) (s + 2 * N + 2)) *
        ENNReal.ofReal (cornerRadialConstant p N (s + 2 * N + 1))) *
        ENNReal.ofReal ((gamma p N A : ℝ) ^ (-s - 2 * N)) := by ac_rfl
    _ = _ := by
      rw [hratio]
      exact (ENNReal.ofReal_mul (huaConstant_pos p hs N).le).symm

end PadicHua
