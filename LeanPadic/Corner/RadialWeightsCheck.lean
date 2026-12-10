import LeanPadic.Corner.RadialWeights
#print axioms PadicHua.pi_scalarHaar_map_inv_mul
#print axioms PadicHua.inv_mul_radial_lintegral_eq
#print axioms PadicHua.weighted_radial_lintegral_eq
#check PadicHua.weighted_radial_lintegral_eq
example (p : ℕ) [Fact p.Prime] (t : ℝ) (ht : 0 < t)
    (a : Fin 0 → ℚ_[p]) (ha : ∀ i, a i ≠ 0) :
    (∫⁻ x : Fin 0 → ℚ_[p], ENNReal.ofReal ((max 1 ‖fun i => x i / a i‖ : ℝ) ^ (-t))
      ∂MeasureTheory.Measure.pi (fun _ : Fin 0 => PadicHua.scalarHaar p)) =
      ENNReal.ofReal (∏ i, ‖a i‖) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ (-t))) := by
  simpa using PadicHua.weighted_radial_lintegral_eq p 0 t (by simpa using ht) a ha
