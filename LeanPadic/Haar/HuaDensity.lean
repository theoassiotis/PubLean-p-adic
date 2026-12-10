module

public import LeanPadic.Haar.GammaInvariance
public import LeanPadic.QSeries

/-! Regularity and Haar-equivalence of the finite Hua density.
Sigma-finiteness is distinct from the separate probability normalization. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem gamma_real_pos {N : ℕ} (Z : FinMat p N) : 0 < (gamma p N Z : ℝ) := by
  have h : (1 : ℝ) ≤ (gamma p N Z : ℝ) := by exact_mod_cast one_le_gamma p Z
  exact lt_of_lt_of_le zero_lt_one h

theorem continuous_huaDensity (s : ℝ) (N : ℕ) : Continuous (huaDensity p s N) := by
  apply ENNReal.continuous_ofReal.comp
  apply continuous_const.mul
  exact (NNReal.continuous_coe.comp (continuous_gamma p N)).rpow_const
    (fun Z => Or.inl (gamma_real_pos p Z).ne')

theorem measurable_huaDensity (s : ℝ) (N : ℕ) : Measurable (huaDensity p s N) :=
  (continuous_huaDensity p s N).measurable

theorem huaDensity_pos {s : ℝ} (hs : -1 < s) {N : ℕ} (Z : FinMat p N) :
    0 < huaDensity p s N Z := by
  apply ENNReal.ofReal_pos.mpr
  exact mul_pos (huaConstant_pos p hs N) (Real.rpow_pos_of_pos (gamma_real_pos p Z) _)

instance finiteHua_sigmaFinite (s : ℝ) (N : ℕ) : SigmaFinite (finiteHua p s N) := by
  have : SigmaFinite (matrixHaar p N) := inferInstanceAs
    (SigmaFinite (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => scalarHaar p))))
  unfold finiteHua huaDensity
  infer_instance

theorem finiteHua_absolutelyContinuous (s : ℝ) (N : ℕ) :
    finiteHua p s N ≪ matrixHaar p N :=
  withDensity_absolutelyContinuous _ _

theorem matrixHaar_absolutelyContinuous_finiteHua {s : ℝ} (hs : -1 < s) (N : ℕ) :
    matrixHaar p N ≪ finiteHua p s N := by
  apply withDensity_absolutelyContinuous' (measurable_huaDensity p s N).aemeasurable
  exact Filter.Eventually.of_forall (fun Z => (huaDensity_pos p hs Z).ne')

theorem finiteHua_null_iff {s : ℝ} (hs : -1 < s) (N : ℕ) (A : Set (FinMat p N)) :
    finiteHua p s N A = 0 ↔ matrixHaar p N A = 0 :=
  ⟨fun h => matrixHaar_absolutelyContinuous_finiteHua p hs N h,
    fun h => finiteHua_absolutelyContinuous p s N h⟩

end PadicHua
