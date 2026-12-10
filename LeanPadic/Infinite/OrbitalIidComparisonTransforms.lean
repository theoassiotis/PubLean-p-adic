module

public import LeanPadic.Infinite.CompactGL

/-! The inverse-transpose automorphism preserves actual compact GL Haar probability. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

def orbitalIntegralGLInvTranspose (N : ℕ) : IntegralGL p N ≃* IntegralGL p N where
  toFun B :=
    { val := B.inv.transpose
      inv := B.val.transpose
      val_inv := by rw [← Matrix.transpose_mul, B.val_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, B.inv_val, Matrix.transpose_one] }
  invFun B :=
    { val := B.inv.transpose
      inv := B.val.transpose
      val_inv := by rw [← Matrix.transpose_mul, B.val_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, B.inv_val, Matrix.transpose_one] }
  left_inv B := Units.ext (Matrix.transpose_transpose B.val)
  right_inv B := Units.ext (Matrix.transpose_transpose B.val)
  map_mul' B C := by
    apply Units.ext
    change (C.inv * B.inv).transpose = B.inv.transpose * C.inv.transpose
    exact Matrix.transpose_mul _ _

@[simp] theorem orbitalIntegralGLInvTranspose_val (N : ℕ) (B : IntegralGL p N) :
    (orbitalIntegralGLInvTranspose p N B).val = B⁻¹.val.transpose := rfl

theorem continuous_orbitalIntegralGLInvTranspose (N : ℕ) :
    Continuous (orbitalIntegralGLInvTranspose p N) := by
  apply (integralGL_val_isClosedEmbedding p N).toIsEmbedding.continuous_iff.mpr
  change Continuous (fun B : IntegralGL p N => B⁻¹.val.transpose)
  exact ((integralGL_val_isClosedEmbedding p N).continuous.comp continuous_inv).matrix_transpose

theorem compactGLHaar_map_orbitalIntegralGLInvTranspose (N : ℕ) :
    (compactGLHaar p N).map (orbitalIntegralGLInvTranspose p N) = compactGLHaar p N := by
  exact (MonoidHom.measurePreserving
    (f := (orbitalIntegralGLInvTranspose p N).toMonoidHom)
    (continuous_orbitalIntegralGLInvTranspose p N)
    (orbitalIntegralGLInvTranspose p N).surjective (by simp)).map_eq

end PadicHua
