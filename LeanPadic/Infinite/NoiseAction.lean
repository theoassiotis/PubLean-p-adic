module

public import LeanPadic.Infinite.NoiseHaar
public import LeanPadic.Infinite.Measurability
public import LeanPadic.Infinite.Action
public import LeanPadic.Infinite.Transpose

/-! Integral row changes of the actual Definition 1.1 random matrix are induced
by continuous additive automorphisms of its product noise. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Mix the initial finite block of an infinite vector. -/
def noiseFiniteRowMix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ_[p])
    (x : ℕ → ℤ_[p]) (i : ℕ) : ℤ_[p] :=
  if hi : i < N then ∑ b : Fin N, M ⟨i, hi⟩ b * x b else x i

@[simp] theorem noiseFiniteRowMix_fin {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ_[p])
    (x : ℕ → ℤ_[p]) (i : Fin N) :
    noiseFiniteRowMix p M x i = (M.mulVec (fun b : Fin N => x b)) i := by
  simp only [noiseFiniteRowMix, dite_eq_left i.isLt, Matrix.mulVec, dotProduct]

theorem noiseFiniteRowMix_mul {N : ℕ} (M L : Matrix (Fin N) (Fin N) ℤ_[p])
    (x : ℕ → ℤ_[p]) :
    noiseFiniteRowMix p M (noiseFiniteRowMix p L x) = noiseFiniteRowMix p (M * L) x := by
  funext i
  by_cases hi : i < N
  · change noiseFiniteRowMix p M (noiseFiniteRowMix p L x) (⟨i, hi⟩ : Fin N) =
      noiseFiniteRowMix p (M * L) x (⟨i, hi⟩ : Fin N)
    have hr : (fun b : Fin N => noiseFiniteRowMix p L x b) =
        L.mulVec (fun b : Fin N => x b) := funext (noiseFiniteRowMix_fin p L x)
    rw [noiseFiniteRowMix_fin p M _ ⟨i, hi⟩,
      noiseFiniteRowMix_fin p (M * L) x ⟨i, hi⟩, hr]
    exact congrFun (Matrix.mulVec_mulVec (fun b : Fin N => x b) M L) _
  · simp only [noiseFiniteRowMix, dite_eq_right hi]

@[simp] theorem noiseFiniteRowMix_one {N : ℕ} (x : ℕ → ℤ_[p]) :
    noiseFiniteRowMix p (1 : Matrix (Fin N) (Fin N) ℤ_[p]) x = x := by
  funext i
  by_cases hi : i < N
  · change noiseFiniteRowMix p (1 : Matrix (Fin N) (Fin N) ℤ_[p]) x
      (⟨i, hi⟩ : Fin N) = _
    rw [noiseFiniteRowMix_fin p _ x ⟨i, hi⟩, Matrix.one_mulVec]
  · simp only [noiseFiniteRowMix, dite_eq_right hi]

/-- Apply the same row change to all X columns and to the Haar-noise matrix W. -/
def noiseLeftMix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ_[p]) (ω : Noise p) : Noise p :=
  fun t => if t.1 = 0 then noiseFiniteRowMix p M (fun b => ω (0, t.2.1, b)) t.2.2
    else if t.1 = 2 then noiseFiniteRowMix p M (fun b => ω (2, b, t.2.2)) t.2.1
    else ω t

@[simp] theorem noiseLeftMix_X {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ_[p])
    (ω : Noise p) (n i : ℕ) :
    noiseLeftMix p M ω (0, n, i) = noiseFiniteRowMix p M (fun b => ω (0, n, b)) i := by
  simp [noiseLeftMix]

@[simp] theorem noiseLeftMix_Y {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ_[p])
    (ω : Noise p) (n j : ℕ) : noiseLeftMix p M ω (1, n, j) = ω (1, n, j) := by
  simp [noiseLeftMix]

@[simp] theorem noiseLeftMix_W {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ_[p])
    (ω : Noise p) (i j : ℕ) :
    noiseLeftMix p M ω (2, i, j) = noiseFiniteRowMix p M (fun b => ω (2, b, j)) i := by
  simp [noiseLeftMix]

theorem noiseLeftMix_mul {N : ℕ} (M L : Matrix (Fin N) (Fin N) ℤ_[p]) (ω : Noise p) :
    noiseLeftMix p M (noiseLeftMix p L ω) = noiseLeftMix p (M * L) ω := by
  funext t
  rcases t with ⟨a, n, i⟩
  by_cases h0 : a = 0
  · subst a
    simp only [noiseLeftMix_X]
    exact congrFun (noiseFiniteRowMix_mul p M L (fun b => ω (0, n, b))) i
  · by_cases h2 : a = 2
    · subst a
      simp only [noiseLeftMix_W]
      exact congrFun (noiseFiniteRowMix_mul p M L (fun b => ω (2, b, i))) n
    · simp only [noiseLeftMix, h0, h2, ite_false]

@[simp] theorem noiseLeftMix_one {N : ℕ} (ω : Noise p) :
    noiseLeftMix p (1 : Matrix (Fin N) (Fin N) ℤ_[p]) ω = ω := by
  funext t
  simp only [noiseLeftMix, noiseFiniteRowMix_one]
  split_ifs with h0 h2
  · congr 1
    exact Prod.ext h0.symm rfl
  · congr 1
    exact Prod.ext h2.symm rfl
  · rfl

theorem noiseLeftMix_add {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ_[p]) (ω ξ : Noise p) :
    noiseLeftMix p M (ω + ξ) = noiseLeftMix p M ω + noiseLeftMix p M ξ := by
  funext t
  simp only [noiseLeftMix, noiseFiniteRowMix, Pi.add_apply]
  split_ifs <;> simp only [mul_add, Finset.sum_add_distrib]

theorem continuous_noiseLeftMix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ_[p]) :
    Continuous (noiseLeftMix p M) := by
  apply continuous_pi
  intro t
  simp only [noiseLeftMix, noiseFiniteRowMix]
  split_ifs <;> fun_prop

/-- The genuine invertible integral change of noise coordinates. -/
def noiseLeftAddEquiv {N : ℕ} (B : IntegralGL p N) : Noise p ≃+ Noise p where
  toFun := noiseLeftMix p B.val
  invFun := noiseLeftMix p B⁻¹.val
  left_inv := fun ω => by
    rw [noiseLeftMix_mul]
    change noiseLeftMix p (B.inv * B.val) ω = ω
    rw [B.inv_val, noiseLeftMix_one]
  right_inv := fun ω => by
    rw [noiseLeftMix_mul]
    change noiseLeftMix p (B.val * B.inv) ω = ω
    rw [B.val_inv, noiseLeftMix_one]
  map_add' := noiseLeftMix_add p B.val

/-- Integral row mixing preserves the actual product noise measure. -/
theorem noiseLaw_map_noiseLeftMix {N : ℕ} (B : IntegralGL p N) :
    (noiseLaw p).map (noiseLeftMix p B.val) = noiseLaw p :=
  noiseLaw_map_addEquiv p (noiseLeftAddEquiv p B)
    (continuous_noiseLeftMix p B.val) (continuous_noiseLeftMix p B⁻¹.val)

/-- The p-adic field embedding commutes with finite integral row mixing. -/
theorem noiseFiniteRowMix_coe {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ_[p])
    (x : ℕ → ℤ_[p]) {i : ℕ} (hi : i < N) :
    (noiseFiniteRowMix p M x i : ℚ_[p]) =
      ∑ b : Fin N, (M ⟨i, hi⟩ b : ℚ_[p]) * (x b : ℚ_[p]) := by
  simp only [noiseFiniteRowMix, dite_eq_left hi, PadicInt.coe_sum, PadicInt.coe_mul]

/-- Row mixing commutes with the actual everywhere convergent source series. -/
theorem randomEntry_noiseLeftMix {N : ℕ} (B : IntegralGL p N) (k : Delta) (ω : Noise p) :
    randomEntry p k (noiseLeftMix p B.val ω) = leftAction p B (randomEntry p k ω) := by
  funext i j
  by_cases hi : i < N
  · let f : Fin N → ℕ → ℚ_[p] := fun b n => if tailExponent k < k.val n then
        diagEntry p (k.val n) * (ω (0, n, b) : ℚ_[p]) * (ω (1, n, j) : ℚ_[p]) else 0
    let c : Fin N → ℚ_[p] := fun b => (B.val ⟨i, hi⟩ b : ℚ_[p])
    have hf (b : Fin N) : Summable (f b) := ergodicSeries_converges p k ω b j
    have hterm (n : ℕ) :
        (if tailExponent k < k.val n then
          diagEntry p (k.val n) * ((noiseLeftMix p B.val ω) (0, n, i) : ℚ_[p]) *
            ((noiseLeftMix p B.val ω) (1, n, j) : ℚ_[p]) else 0) =
          ∑ b : Fin N, c b * f b n := by
      rw [noiseLeftMix_X, noiseLeftMix_Y]
      by_cases hn : tailExponent k < k.val n
      · simp only [hn, ite_true, noiseFiniteRowMix_coe p _ _ hi, Finset.mul_sum,
          Finset.sum_mul, f, c]
        apply Finset.sum_congr rfl
        intro b hb
        ring
      · simp only [hn, ite_false, f, mul_zero, Finset.sum_const_zero]
    have hseries :
        (∑' n : ℕ, if tailExponent k < k.val n then
          diagEntry p (k.val n) * ((noiseLeftMix p B.val ω) (0, n, i) : ℚ_[p]) *
            ((noiseLeftMix p B.val ω) (1, n, j) : ℚ_[p]) else 0) =
        ∑ b : Fin N, c b * ∑' n : ℕ, f b n := by
      calc
        _ = ∑' n : ℕ, ∑ b : Fin N, c b * f b n := tsum_congr hterm
        _ = ∑ b : Fin N, ∑' n : ℕ, c b * f b n :=
          Summable.tsum_finsetSum (fun b _ => (hf b).mul_left (c b))
        _ = _ := by simp only [tsum_mul_left]
    simp only [randomEntry, leftAction, dite_eq_left hi]
    rw [hseries, noiseLeftMix_W, noiseFiniteRowMix_coe p _ _ hi,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    change c b * (∑' n : ℕ, f b n) +
      diagEntry p (tailExponent k) * ((B.val ⟨i, hi⟩ b : ℚ_[p]) * (ω (2, b, j) : ℚ_[p])) =
      (B.val ⟨i, hi⟩ b : ℚ_[p]) * ((∑' n : ℕ, f b n) +
        diagEntry p (tailExponent k) * (ω (2, b, j) : ℚ_[p]))
    dsimp [c]
    ring
  · simp only [randomEntry, leftAction, noiseLeftMix_X,
      noiseLeftMix_Y, noiseLeftMix_W, noiseFiniteRowMix, dite_eq_right hi]

/-- Every Definition 1.1 law is invariant under all finite integral row changes. -/
theorem ergodicLaw_map_leftAction (k : Delta) {N : ℕ} (B : IntegralGL p N) :
    (ergodicLaw p k).map (leftAction p B) = ergodicLaw p k := by
  rw [ergodicLaw, Measure.map_map (measurable_leftAction p B) (randomEntry_measurable p k)]
  have hcomp : leftAction p B ∘ randomEntry p k =
      randomEntry p k ∘ noiseLeftMix p B.val := by
    funext ω
    exact (randomEntry_noiseLeftMix p B k ω).symm
  rw [hcomp, ← Measure.map_map (randomEntry_measurable p k)
    (continuous_noiseLeftMix p B.val).measurable, noiseLaw_map_noiseLeftMix]

/-- Every Definition 1.1 law is invariant under all finite integral column changes. -/
theorem ergodicLaw_map_rightAction (k : Delta) {N : ℕ} (C : IntegralGL p N) :
    (ergodicLaw p k).map (rightAction p C) = ergodicLaw p k :=
  map_rightAction_eq_of_transpose_left p (ergodicLaw p k) (ergodicLaw_map_transpose p k)
    (fun _ B => ergodicLaw_map_leftAction p k B) C

/-- The actual Definition 1.1 law satisfies the full invariance predicate. -/
theorem ergodicLaw_isInvariant (k : Delta) : IsInvariant p (ergodicLaw p k) :=
  isInvariant_of_transpose_left p (ergodicLaw p k) (ergodicLaw_map_transpose p k)
    (fun _ B => ergodicLaw_map_leftAction p k B)

end PadicHua
