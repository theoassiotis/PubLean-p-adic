import LeanPadic.Infinite.HaarFrames
#print axioms PadicHua.ae_eventually_unit_X_frame
#print axioms PadicHua.ae_eventually_unit_Y_frame
#print axioms PadicHua.ae_eventually_unit_XY_frames
#check PadicHua.ae_eventually_unit_X_frame
#check PadicHua.ae_eventually_unit_XY_frames
open MeasureTheory
example (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ∀ᵐ ω ∂PadicHua.noiseLaw p, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ f : Fin r → Fin N,
      IsUnit (Matrix.of (fun a b : Fin r => ω (0, b.val, (f a).val))) :=
  PadicHua.ae_eventually_unit_X_frame p r
example :
    ∀ᵐ ω ∂PadicHua.noiseLaw 2, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ f : Fin 0 → Fin N,
      IsUnit (Matrix.of (fun a b : Fin 0 => ω (1, b.val, (f a).val))) :=
  PadicHua.ae_eventually_unit_Y_frame 2 0
