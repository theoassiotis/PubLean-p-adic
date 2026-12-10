module

public import LeanPadic.Haar.PolynomialNull

/-! Singular finite matrices are Haar-null, and hence null under each 
Hua density. This is the full-rank qualification in Definition 1.4, footnote 4,
of arXiv:2009.04762v2, p. 5; no probability normalization is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The finite list of all matrix entries, bundled as an additive equivalence. -/
def matrixEntryEquiv (N : ℕ) :
    (Fin (Fintype.card (Fin N × Fin N)) → ℚ_[p]) ≃+ FinMat p N where
  toFun x i j := x (Fintype.equivFin (Fin N × Fin N) (i, j))
  invFun Z t := Z ((Fintype.equivFin (Fin N × Fin N)).symm t).1
    ((Fintype.equivFin (Fin N × Fin N)).symm t).2
  left_inv x := by
    funext t
    exact congrArg x ((Fintype.equivFin (Fin N × Fin N)).apply_symm_apply t)
  right_inv Z := by
    funext i j
    simp
  map_add' x y := rfl

theorem continuous_matrixEntryEquiv (N : ℕ) : Continuous (matrixEntryEquiv p N) := by
  exact continuous_matrix (fun i j => continuous_apply _)

theorem continuous_matrixEntryEquiv_symm (N : ℕ) : Continuous (matrixEntryEquiv p N).symm := by
  change Continuous (fun Z : FinMat p N => fun t =>
    Z ((Fintype.equivFin (Fin N × Fin N)).symm t).1
      ((Fintype.equivFin (Fin N × Fin N)).symm t).2)
  apply continuous_pi
  intro t
  exact (continuous_apply _).comp (continuous_apply _)

/-- The determinant polynomial in the finite list of matrix coordinates. -/
def matrixDetPolynomial (N : ℕ) : MvPolynomial (Fin (Fintype.card (Fin N × Fin N))) ℚ_[p] :=
  Matrix.det (fun i j : Fin N => MvPolynomial.X (Fintype.equivFin (Fin N × Fin N) (i, j)))

theorem eval_matrixDetPolynomial (N : ℕ)
    (x : Fin (Fintype.card (Fin N × Fin N)) → ℚ_[p]) :
    MvPolynomial.eval x (matrixDetPolynomial p N) = (matrixEntryEquiv p N x).det := by
  have h := (MvPolynomial.eval x).map_det
    (fun i j : Fin N => MvPolynomial.X (Fintype.equivFin (Fin N × Fin N) (i, j)))
  have hM : (MvPolynomial.eval x).mapMatrix
      (fun i j : Fin N => MvPolynomial.X (Fintype.equivFin (Fin N × Fin N) (i, j))) =
        matrixEntryEquiv p N x := by
    apply Matrix.ext
    intro i j
    exact MvPolynomial.eval_X _
  exact h.trans (congrArg Matrix.det hM)

theorem matrixDetPolynomial_ne_zero (N : ℕ) : matrixDetPolynomial p N ≠ 0 := by
  intro h
  have heval := eval_matrixDetPolynomial p N ((matrixEntryEquiv p N).symm 1)
  rw [h, map_zero, (matrixEntryEquiv p N).apply_symm_apply, Matrix.det_one] at heval
  exact zero_ne_one heval

/-- The determinant-zero locus is null for the additive matrix Haar
measure, including the empty matrix whose determinant is one. -/
theorem matrixHaar_det_zero (N : ℕ) : matrixHaar p N {Z | Z.det = 0} = 0 := by
  let n := Fintype.card (Fin N × Fin N)
  let μ := Measure.pi (fun _ : Fin n => scalarHaar p)
  let e := matrixEntryEquiv p N
  have he : Continuous e := continuous_matrixEntryEquiv p N
  have he' : Continuous e.symm := continuous_matrixEntryEquiv_symm p N
  have : Measure.IsAddHaarMeasure (scalarHaar p) := by
    unfold scalarHaar
    infer_instance
  have : Measure.IsAddHaarMeasure μ := by unfold μ; infer_instance
  have : Measure.IsAddHaarMeasure (μ.map e) := e.isAddHaarMeasure_map μ he he'
  have : SigmaFinite (matrixHaar p N) := by
    have h : SigmaFinite (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => scalarHaar p))) :=
      inferInstance
    exact h
  have : LocallyCompactSpace (FinMat p N) :=
    inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → ℚ_[p]))
  have : SecondCountableTopology (FinMat p N) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℚ_[p]))
  have hnull : μ {x | (e x).det = 0} = 0 := by
    have h := mvPolynomial_eval_ne_zero_ae_fin p n (matrixDetPolynomial p N) (matrixDetPolynomial_ne_zero p N)
    have h' : ∀ᵐ x ∂μ, (e x).det ≠ 0 := by
      filter_upwards [h] with x hx
      intro hz
      exact hx ((eval_matrixDetPolynomial p N x).trans hz)
    simpa only [not_not] using (ae_iff.mp h')
  have hmap : μ.map e {Z : FinMat p N | Z.det = 0} = 0 := by
    have hm : MeasurableSet {Z : FinMat p N | Z.det = 0} :=
      (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet
    exact (Measure.map_apply he.measurable hm).trans hnull
  exact Measure.absolutelyContinuous_isAddHaarMeasure (matrixHaar p N) (μ.map e) hmap

/-- Any of the finite Hua densities assigns zero mass to singular
matrices; this needs no finite-mass or probability assertion. -/
theorem finiteHua_det_zero (s : ℝ) (N : ℕ) : finiteHua p s N {Z | Z.det = 0} = 0 :=
  withDensity_absolutelyContinuous _ _ (matrixHaar_det_zero p N)

/-- The exact full-rank assertion for the paper's parameter range. -/
theorem finiteHuaFullRank (s : ℝ) (_hs : -1 < s) (N : ℕ) (_hN : 1 ≤ N) :
    finiteHua p s N {Z | Z.det = 0} = 0 :=
  finiteHua_det_zero p s N

end PadicHua
