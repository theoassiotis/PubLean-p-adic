import LeanPadic.Corner.Radial
#print axioms PadicHua.radial_lintegral_eq
#print axioms PadicHua.pi_scalarHaar_norm_le_prime_pow
#check PadicHua.radial_lintegral_eq
example (p : ℕ) [Fact p.Prime] (t : ℝ) (ht : 0 < t) :
    (∫⁻ x : Fin 0 → ℚ_[p], ENNReal.ofReal ((max 1 ‖x‖ : ℝ) ^ (-t))
      ∂MeasureTheory.Measure.pi (fun _ : Fin 0 => PadicHua.scalarHaar p)) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ (-t))) := by
  simpa using PadicHua.radial_lintegral_eq p 0 t (by simpa using ht)
example (m : ℕ) (t : ℝ) (ht : (m : ℝ) < t) :
    (∫⁻ x : Fin m → ℚ_[2], ENNReal.ofReal ((max 1 ‖x‖ : ℝ) ^ (-t))
      ∂MeasureTheory.Measure.pi (fun _ : Fin m => PadicHua.scalarHaar 2)) =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-t)) / (1 - (2 : ℝ) ^ ((m : ℝ) - t))) :=
  PadicHua.radial_lintegral_eq 2 m t ht
