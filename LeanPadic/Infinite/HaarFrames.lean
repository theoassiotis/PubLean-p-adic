module

public import LeanPadic.Infinite.BlockSwap
public import LeanPadic.Infinite.ProductZeroOne
public import LeanPadic.Haar.Residue

/-! Almost-sure integral unit frames in the actual independent Haar noise. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- A finite family of spatial rows whose first r mode coordinates reduce to identity. -/
def haarFrameEvent (mode : Fin 3) (r : ℕ) : Set (Noise p) :=
  {ω | ∃ f : Fin r → ℕ, ∀ a b : Fin r,
    PadicInt.toZMod (ω (mode, b.val, f a)) = (if a = b then 1 else 0 : ZMod p)}

theorem isOpen_haarFrameEvent (mode : Fin 3) (r : ℕ) : IsOpen (haarFrameEvent p mode r) := by
  unfold haarFrameEvent
  simp only [Set.ofPred_exists, Set.ofPred_forall]
  apply isOpen_iUnion
  intro f
  apply isOpen_iInter_of_finite
  intro a
  apply isOpen_iInter_of_finite
  intro b
  exact (isOpen_discrete {if a = b then (1 : ZMod p) else 0}).preimage
    ((continuous_toZMod p).comp
      (show Continuous (fun ω : Noise p => ω (mode, b.val, f a)) from continuous_apply _))

theorem haarFrameEvent_nonempty (mode : Fin 3) (r : ℕ) :
    (haarFrameEvent p mode r).Nonempty := by
  refine ⟨(fun z => if z.2.2 = z.2.1 then 1 else 0), fun a => a.val, ?_⟩
  intro a b
  by_cases hab : a = b
  · simp [hab]
  · have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    simp [hab, hab']

/-- A prescribed identity residue frame has positive chance somewhere in the noise. -/
theorem haarFrameEvent_pos (mode : Fin 3) (r : ℕ) :
    0 < noiseLaw p (haarFrameEvent p mode r) :=
  (isOpen_haarFrameEvent p mode r).measure_pos (noiseLaw p) (haarFrameEvent_nonempty p mode r)

/-- Spatial block swaps preserve existence of a residue identity frame. -/
theorem haarFrameEvent_blockSwap (mode : Fin 3) (hmode : mode ≠ 2) (r M : ℕ) :
    (blockSwapNoise p M) ⁻¹' haarFrameEvent p mode r = haarFrameEvent p mode r := by
  ext ω
  simp only [Set.mem_preimage, haarFrameEvent, Set.mem_ofPred_eq, blockSwapNoise,
    AddEquiv.coe_mk, Equiv.coe_fn_mk, blockSwapNoiseIndex, hmode, ite_false]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun a => blockSwapNat M (f a), hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun a => blockSwapNat M (f a), ?_⟩
    intro a b
    rw [blockSwapNat_involutive M (f a)]
    exact hf a b

/-- With probability one, some finite set of rows supplies an identity residue frame. -/
theorem ae_haarFrameEvent (mode : Fin 3) (hmode : mode ≠ 2) (r : ℕ) :
    ∀ᵐ ω ∂noiseLaw p, ω ∈ haarFrameEvent p mode r := by
  have hzeroone := infinitePi_zero_one_of_displacing_permutations (integerHaar p)
    (isOpen_haarFrameEvent p mode r).measurableSet (fun F => by
      obtain ⟨M, hM⟩ := exists_blockSwapNoiseIndex_disjoint F
      exact ⟨blockSwapNoiseIndex M, hM, noiseLaw_measurePreserving_blockSwapNoise p M,
        haarFrameEvent_blockSwap p mode hmode r M⟩)
  have hone : noiseLaw p (haarFrameEvent p mode r) = 1 := by
    cases hzeroone with
    | inl hzero => exact False.elim ((haarFrameEvent_pos p mode r).ne' hzero)
    | inr hone => exact hone
  rw [ae_iff]
  change noiseLaw p (haarFrameEvent p mode r)ᶜ = 0
  rw [measure_compl (isOpen_haarFrameEvent p mode r).measurableSet (by finiteness), hone]
  simp

/-- A square integral matrix reducing to identity is an integral matrix unit. -/
theorem isUnit_matrix_of_toZMod_eq_one {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ_[p])
    (hA : PadicInt.toZMod.mapMatrix A = 1) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det A).mpr
  by_contra hunit
  have hker : A.det ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod]
    exact (IsLocalRing.mem_maximalIdeal A.det).mpr hunit
  have hzero : PadicInt.toZMod A.det = 0 := RingHom.mem_ker.mp hker
  have hone : PadicInt.toZMod A.det = 1 := by
    rw [RingHom.map_det, hA, Matrix.det_one]
  exact zero_ne_one (hzero.symm.trans hone)

/-- Every fixed finite collection of mode columns almost surely has an integral unit row minor. -/
theorem ae_exists_unit_noise_frame (mode : Fin 3) (hmode : mode ≠ 2) (r : ℕ) :
    ∀ᵐ ω ∂noiseLaw p, ∃ f : Fin r → ℕ,
      IsUnit (Matrix.of (fun a b : Fin r => ω (mode, b.val, f a))) := by
  filter_upwards [ae_haarFrameEvent p mode hmode r] with ω hω
  obtain ⟨f, hf⟩ := hω
  refine ⟨f, isUnit_matrix_of_toZMod_eq_one p _ ?_⟩
  ext a b
  exact hf a b

/-- Unit frames remain visible in every sufficiently large initial spatial corner,
including the empty frame r=0. -/
theorem ae_eventually_unit_noise_frame (mode : Fin 3) (hmode : mode ≠ 2) (r : ℕ) :
    ∀ᵐ ω ∂noiseLaw p, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ f : Fin r → Fin N,
      IsUnit (Matrix.of (fun a b : Fin r => ω (mode, b.val, (f a).val))) := by
  filter_upwards [ae_exists_unit_noise_frame p mode hmode r] with ω hω
  obtain ⟨f, hf⟩ := hω
  let N0 := Finset.univ.sup f + 1
  refine ⟨N0, fun N hN => ?_⟩
  have hlt (a : Fin r) : f a < N := by
    have hle := Finset.le_sup (f := f) (Finset.mem_univ a)
    dsimp [N0] at hN
    omega
  exact ⟨fun a => ⟨f a, hlt a⟩, hf⟩

/-- The X noise columns of Definition 1.1 have eventual unit frames. -/
theorem ae_eventually_unit_X_frame (r : ℕ) :
    ∀ᵐ ω ∂noiseLaw p, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ f : Fin r → Fin N,
      IsUnit (Matrix.of (fun a b : Fin r => ω (0, b.val, (f a).val))) :=
  ae_eventually_unit_noise_frame p 0 (by decide) r

/-- The Y noise columns of Definition 1.1 have eventual unit frames. -/
theorem ae_eventually_unit_Y_frame (r : ℕ) :
    ∀ᵐ ω ∂noiseLaw p, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ f : Fin r → Fin N,
      IsUnit (Matrix.of (fun a b : Fin r => ω (1, b.val, (f a).val))) :=
  ae_eventually_unit_noise_frame p 1 (by decide) r

/-- Both independent noise families have unit frames in every sufficiently large corner. -/
theorem ae_eventually_unit_XY_frames (r : ℕ) :
    ∀ᵐ ω ∂noiseLaw p, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (∃ f : Fin r → Fin N,
        IsUnit (Matrix.of (fun a b : Fin r => ω (0, b.val, (f a).val)))) ∧
      (∃ g : Fin r → Fin N,
        IsUnit (Matrix.of (fun a b : Fin r => ω (1, b.val, (g a).val)))) := by
  filter_upwards [ae_eventually_unit_X_frame p r, ae_eventually_unit_Y_frame p r]
    with ω hX hY
  obtain ⟨NX, hX⟩ := hX
  obtain ⟨NY, hY⟩ := hY
  exact ⟨max NX NY, fun N hN => ⟨hX N ((le_max_left _ _).trans hN),
    hY N ((le_max_right _ _).trans hN)⟩⟩

end PadicHua
