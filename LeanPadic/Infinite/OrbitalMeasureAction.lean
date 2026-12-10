module

public import LeanPadic.Infinite.CompactGL
public import LeanPadic.Singular.Strata
public import LeanPadic.Haar.MatrixInvariance

/-! Joint continuity and composition of the two-sided finite action. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

instance orbitalIntegralGL_secondCountableTopology (N : ℕ) :
    SecondCountableTopology (IntegralGL p N) := by
  let : SecondCountableTopology (Matrix (Fin N) (Fin N) ℤ_[p]) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℤ_[p]))
  exact (integralGL_val_isClosedEmbedding p N).toIsEmbedding.secondCountableTopology

@[simp] theorem finiteAction_one (N : ℕ) (Z : FinMat p N) :
    finiteAction p (1 : IntegralGL p N) 1 Z = Z := by
  simp only [finiteAction, inv_one, rationalMatrix_one, Matrix.one_mul, Matrix.mul_one]

theorem finiteAction_comp {N : ℕ} (B C D E : IntegralGL p N) (Z : FinMat p N) :
    finiteAction p B C (finiteAction p D E Z) = finiteAction p (B * D) (C * E) Z := by
  simp only [finiteAction, rationalMatrix_mul, mul_inv_rev, Matrix.mul_assoc]

theorem continuous_rationalMatrix (N : ℕ) :
    Continuous (rationalMatrix p (N := N)) := by
  have hv : Continuous (fun B : IntegralGL p N =>
      (B.val : Matrix (Fin N) (Fin N) ℤ_[p])) := Units.continuous_val
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_subtype_val.comp
    ((continuous_apply j).comp ((continuous_apply i).comp hv))

/-- The finite action is jointly continuous in both integral bases and its matrix. -/
theorem continuous_finiteAction_joint (N : ℕ) :
    Continuous (fun z : (IntegralGL p N × IntegralGL p N) × FinMat p N =>
      finiteAction p z.1.1 z.1.2 z.2) := by
  unfold finiteAction
  exact (((continuous_rationalMatrix p N).comp continuous_fst.fst).mul continuous_snd).mul
    ((continuous_rationalMatrix p N).comp (continuous_fst.snd.inv))

/-- Every action image of the literal diagonal lies in its singular stratum. -/
theorem singularWitness_finiteAction_diagonal {N : ℕ} (k : DeltaN N)
    (B C : IntegralGL p N) :
    singularWitness p (finiteAction p B C (Matrix.diagonal (fun j => diagEntry p (k.val j)))) k :=
  ⟨B, C⁻¹, rfl⟩

@[simp] theorem singularNumbers_finiteAction_diagonal {N : ℕ} (k : DeltaN N)
    (B C : IntegralGL p N) :
    singularNumbers p N (finiteAction p B C (Matrix.diagonal (fun j => diagEntry p (k.val j)))) = k :=
  singularNumbers_eq_of_witness p _ _ (singularWitness_finiteAction_diagonal p k B C)

end PadicHua
