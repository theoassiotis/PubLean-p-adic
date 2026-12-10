module

public import LeanPadic.Haar.MatrixInvariance
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Nonzero finite-variable polynomials have null zero sets for products of
p-adic additive Haar measure. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

instance scalarHaar_nullSingletonClass : NullSingletonClass (scalarHaar p) := by
  have : Measure.IsAddHaarMeasure (scalarHaar p) := by
    unfold scalarHaar
    infer_instance
  infer_instance

/-- A nonzero univariate polynomial vanishes only on a Haar-null finite set. -/
theorem polynomial_eval_ne_zero_ae (f : Polynomial ℚ_[p]) (hf : f ≠ 0) :
    ∀ᵐ x ∂scalarHaar p, Polynomial.eval x f ≠ 0 := by
  have h := (Polynomial.finite_setOfPred_isRoot hf).measure_zero (scalarHaar p)
  exact ae_iff.mpr (by simpa only [not_not, Polynomial.IsRoot] using h)

/-- A nonzero polynomial in finitely many p-adic variables is nonzero almost
everywhere for the finite product of additive Haar measures. -/
theorem mvPolynomial_eval_ne_zero_ae_fin (n : ℕ) (f : MvPolynomial (Fin n) ℚ_[p]) (hf : f ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => scalarHaar p), MvPolynomial.eval x f ≠ 0 := by
  induction n with
  | zero =>
    let c := MvPolynomial.isEmptyAlgEquiv ℚ_[p] (Fin 0) f
    have hfc : f = MvPolynomial.C c := by
      exact ((MvPolynomial.isEmptyAlgEquiv ℚ_[p] (Fin 0)).symm_apply_apply f).symm
    have hc : c ≠ 0 := by
      intro h
      apply hf
      rw [hfc, h, map_zero]
    exact Filter.Eventually.of_forall (fun x => by simpa only [hfc, MvPolynomial.eval_C] using hc)
  | succ n ih =>
    let q := MvPolynomial.finSuccEquiv ℚ_[p] n f
    have hq : q ≠ 0 := by
      intro h
      apply hf
      apply (MvPolynomial.finSuccEquiv ℚ_[p] n).injective
      change (MvPolynomial.finSuccEquiv ℚ_[p] n) f = 0 at h
      simpa only [map_zero] using h
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    have htail : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => scalarHaar p),
        ∀ᵐ y ∂scalarHaar p, MvPolynomial.eval (Fin.cons y x) f ≠ 0 := by
      filter_upwards [ih q.leadingCoeff hlc] with x hx
      have hmap : Polynomial.map (MvPolynomial.eval x) q ≠ 0 := by
        intro h
        have hc := congrArg (fun g : Polynomial ℚ_[p] => g.coeff q.natDegree) h
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
        exact hx hc
      simpa only [MvPolynomial.eval_eq_eval_mv_eval'] using
        polynomial_eval_ne_zero_ae p (Polynomial.map (MvPolynomial.eval x) q) hmap
    have hm : MeasurableSet {z : ℚ_[p] × (Fin n → ℚ_[p]) |
        MvPolynomial.eval (Fin.cons z.1 z.2) f ≠ 0} := by
      have hc : Continuous (fun z : ℚ_[p] × (Fin n → ℚ_[p]) => (Fin.cons z.1 z.2 : Fin (n + 1) → ℚ_[p])) := by
        apply continuous_pi
        intro i
        cases i using Fin.cases with
        | zero => exact continuous_fst
        | succ j => exact (continuous_apply j).comp continuous_snd
      exact (isClosed_eq ((MvPolynomial.continuous_eval f).comp hc) continuous_const).measurableSet.compl
    have hprod : ∀ᵐ z ∂(scalarHaar p).prod (Measure.pi (fun _ : Fin n => scalarHaar p)),
        MvPolynomial.eval (Fin.cons z.1 z.2) f ≠ 0 :=
      (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr htail)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℚ_[p]) (0 : Fin (n + 1))
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => scalarHaar p)
      (0 : Fin (n + 1))
    have hpre := he.quasiMeasurePreserving.ae hprod
    simpa [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv] using hpre

end PadicHua
