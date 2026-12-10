module

public import LeanPadic.Infinite.NoiseHaar
public import LeanPadic.Infinite.Measurability
public import LeanPadic.Infinite.Action

/-! Transposition of the actual Definition 1.1 laws, and the passage from
left invariance to the two-sided action. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical BigOperators
namespace PadicHua

/-- Swap the two rank-one noise families and transpose the residual matrix noise. -/
def transposeNoiseIndex (z : NoiseIndex) : NoiseIndex :=
  if z.1 = 0 then (1, z.2.1, z.2.2)
  else if z.1 = 1 then (0, z.2.1, z.2.2)
  else (2, z.2.2, z.2.1)

theorem transposeNoiseIndex_involutive : Function.Involutive transposeNoiseIndex := by
  rintro ⟨a, n, i⟩
  fin_cases a <;> simp [transposeNoiseIndex]

variable (p : ℕ) [Fact p.Prime]

/-- The continuous additive noise-coordinate involution implementing transposition. -/
def transposeNoise : Noise p ≃+ Noise p where
  toFun ω z := ω (transposeNoiseIndex z)
  invFun ω z := ω (transposeNoiseIndex z)
  left_inv ω := by
    funext z
    exact congrArg ω (transposeNoiseIndex_involutive z)
  right_inv ω := by
    funext z
    exact congrArg ω (transposeNoiseIndex_involutive z)
  map_add' _ _ := rfl

theorem continuous_transposeNoise : Continuous (transposeNoise p) :=
  continuous_pi (fun _ => continuous_apply _)

theorem continuous_transposeNoise_symm : Continuous (transposeNoise p).symm :=
  continuous_pi (fun _ => continuous_apply _)

/-- The actual product noise law is unchanged by this coordinate involution. -/
theorem noiseLaw_map_transposeNoise : (noiseLaw p).map (transposeNoise p) = noiseLaw p :=
  noiseLaw_map_addEquiv p (transposeNoise p) (continuous_transposeNoise p)
    (continuous_transposeNoise_symm p)

/-- Transposition of the infinite matrix coordinate space. -/
def infMatTranspose (Z : InfMat p) : InfMat p := fun i j => Z j i

@[simp] theorem infMatTranspose_involutive (Z : InfMat p) :
    infMatTranspose p (infMatTranspose p Z) = Z := rfl

/-- Transposition acts on the actual convergent series by swapping its two noises. -/
theorem randomEntry_transposeNoise (k : Delta) (ω : Noise p) :
    randomEntry p k (transposeNoise p ω) = infMatTranspose p (randomEntry p k ω) := by
  funext i j
  change (∑' n : ℕ, if tailExponent k < k.val n then
    diagEntry p (k.val n) * (ω (1, n, i) : ℚ_[p]) * (ω (0, n, j) : ℚ_[p]) else 0) +
    diagEntry p (tailExponent k) * (ω (2, j, i) : ℚ_[p]) =
    (∑' n : ℕ, if tailExponent k < k.val n then
    diagEntry p (k.val n) * (ω (0, n, j) : ℚ_[p]) * (ω (1, n, i) : ℚ_[p]) else 0) +
    diagEntry p (tailExponent k) * (ω (2, j, i) : ℚ_[p])
  congr 1
  apply tsum_congr
  intro n
  split_ifs <;> ring

theorem continuous_infMat_transpose :
    Continuous (infMatTranspose p) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply _).comp (continuous_apply _)

theorem measurable_infMat_transpose :
    Measurable (infMatTranspose p) :=
  (continuous_infMat_transpose p).measurable

/-- Every actual Definition 1.1 law is invariant under matrix transposition. -/
theorem ergodicLaw_map_transpose (k : Delta) :
    (ergodicLaw p k).map (infMatTranspose p) = ergodicLaw p k := by
  rw [ergodicLaw, Measure.map_map (measurable_infMat_transpose p) (randomEntry_measurable p k)]
  have heq : infMatTranspose p ∘ randomEntry p k = randomEntry p k ∘ transposeNoise p := by
    funext ω
    exact (randomEntry_transposeNoise p k ω).symm
  rw [heq, ← Measure.map_map (randomEntry_measurable p k)
    (continuous_transposeNoise p).measurable, noiseLaw_map_transposeNoise]

/-- Transposition of an integral matrix unit, with its transposed inverse. -/
def transposeIntegralGL {N : ℕ} (B : IntegralGL p N) : IntegralGL p N where
  val := B.val.transpose
  inv := B.inv.transpose
  val_inv := by rw [← Matrix.transpose_mul, B.inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, B.val_inv, Matrix.transpose_one]

@[simp] theorem rationalMatrix_transposeIntegralGL {N : ℕ} (B : IntegralGL p N)
    (i j : Fin N) :
    rationalMatrix p (transposeIntegralGL p B) i j = rationalMatrix p B j i := rfl

/-- A right action is a transposed left action with the inverse-transposed unit. -/
theorem rightAction_eq_transpose_leftAction {N : ℕ} (C : IntegralGL p N) (Z : InfMat p) :
    rightAction p C Z =
      infMatTranspose p (leftAction p (transposeIntegralGL p C⁻¹) (infMatTranspose p Z)) := by
  funext i j
  by_cases hj : j < N
  · simp only [rightAction, infMatTranspose, leftAction, dite_eq_left hj,
      rationalMatrix_transposeIntegralGL]
    apply Finset.sum_congr rfl
    intro b hb
    exact mul_comm _ _
  · simp only [rightAction, infMatTranspose, leftAction, dite_eq_right hj]

/-- Transpose invariance turns all left-action invariances into all right-action
invariances. This is valid for an arbitrary measure on the matrix space. -/
theorem map_rightAction_eq_of_transpose_left (μ : Measure (InfMat p))
    (hT : μ.map (infMatTranspose p) = μ)
    (hL : ∀ (N : ℕ) (B : IntegralGL p N), μ.map (leftAction p B) = μ)
    {N : ℕ} (C : IntegralGL p N) : μ.map (rightAction p C) = μ := by
  calc
    _ = ((μ.map (infMatTranspose p)).map
        (leftAction p (transposeIntegralGL p C⁻¹))).map (infMatTranspose p) := by
      rw [Measure.map_map (measurable_infMat_transpose p) (measurable_leftAction p _),
        Measure.map_map ((measurable_infMat_transpose p).comp (measurable_leftAction p _))
          (measurable_infMat_transpose p)]
      congr 1
      funext Z
      exact rightAction_eq_transpose_leftAction p C Z
    _ = μ := by rw [hT, hL, hT]

/-- Transpose invariance and all left-action invariances imply the full 
invariance predicate, without a finiteness or probability assumption. -/
theorem isInvariant_of_transpose_left (μ : Measure (InfMat p))
    (hT : μ.map (infMatTranspose p) = μ)
    (hL : ∀ (N : ℕ) (B : IntegralGL p N), μ.map (leftAction p B) = μ) :
    IsInvariant p μ := by
  intro N B C
  change μ.map (leftAction p B ∘ rightAction p C) = μ
  rw [← Measure.map_map (measurable_leftAction p B) (measurable_rightAction p C),
    map_rightAction_eq_of_transpose_left p μ hT hL C, hL]

end PadicHua
