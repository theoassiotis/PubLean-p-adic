module

public import LeanPadic.Corner.Radial

/-! Coordinate dilations for finite-product radial integrals. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Dividing each coordinate by a nonzero scalar multiplies pushforward volume
by the product of the scalar norms. -/
theorem pi_scalarHaar_map_inv_mul (m : ℕ) (a : Fin m → ℚ_[p]) (ha : ∀ i, a i ≠ 0) :
    (Measure.pi (fun _ : Fin m => scalarHaar p)).map
      (fun x : Fin m → ℚ_[p] => fun i => (a i)⁻¹ * x i) =
      (∏ i, ‖a i‖₊) • Measure.pi (fun _ : Fin m => scalarHaar p) := by
  have hm := measurePreserving_pi (fun _ : Fin m => scalarHaar p)
    (fun i : Fin m => ‖a i‖₊ • scalarHaar p)
    (f := fun i x => (a i)⁻¹ * x) (fun i =>
      { measurable := by fun_prop
        map_eq := by
          simpa only [nnnorm_inv, inv_inv] using
            scalarHaar_map_mul p (a i)⁻¹ (inv_ne_zero (ha i)) })
  rw [hm.map_eq]
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul,
    ENNReal.ofNNReal_finsetProd, Finset.prod_mul_distrib]

/-- The radial integral after a coordinatewise inverse dilation. -/
theorem inv_mul_radial_lintegral_eq (m : ℕ) (t : ℝ) (ht : (m : ℝ) < t)
    (a : Fin m → ℚ_[p]) (ha : ∀ i, a i ≠ 0) :
    (∫⁻ x : Fin m → ℚ_[p],
      ENNReal.ofReal ((max 1 ‖fun i => (a i)⁻¹ * x i‖ : ℝ) ^ (-t))
      ∂Measure.pi (fun _ : Fin m => scalarHaar p)) =
      ENNReal.ofReal (∏ i, ‖a i‖) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ ((m : ℝ) - t))) := by
  have hf : Measurable (fun x : Fin m → ℚ_[p] =>
      ENNReal.ofReal ((max 1 ‖x‖ : ℝ) ^ (-t))) := by fun_prop
  rw [← lintegral_map hf (by fun_prop), pi_scalarHaar_map_inv_mul p m a ha,
    lintegral_smul_measure, radial_lintegral_eq p m t ht]
  simp only [ENNReal.smul_def, smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg (a i)), ENNReal.ofNNReal_finsetProd]
  apply Finset.prod_congr rfl
  intro i hi
  exact (ENNReal.ofReal_coe_nnreal (p := ‖a i‖₊)).symm

/-- Division form of the coordinatewise weighted radial integral. -/
theorem weighted_radial_lintegral_eq (m : ℕ) (t : ℝ) (ht : (m : ℝ) < t)
    (a : Fin m → ℚ_[p]) (ha : ∀ i, a i ≠ 0) :
    (∫⁻ x : Fin m → ℚ_[p],
      ENNReal.ofReal ((max 1 ‖fun i => x i / a i‖ : ℝ) ^ (-t))
      ∂Measure.pi (fun _ : Fin m => scalarHaar p)) =
      ENNReal.ofReal (∏ i, ‖a i‖) *
        ENNReal.ofReal ((1 - (p : ℝ) ^ (-t)) / (1 - (p : ℝ) ^ ((m : ℝ) - t))) := by
  simpa only [div_eq_mul_inv, mul_comm] using inv_mul_radial_lintegral_eq p m t ht a ha

/-- A scalar of norm at least one obtained by retaining only a nonintegral input. -/
def radialFieldClamp (d : ℚ_[p]) : ℚ_[p] := if 1 < ‖d‖ then d else 1

@[simp] theorem radialFieldClamp_ne_zero (d : ℚ_[p]) : radialFieldClamp p d ≠ 0 := by
  unfold radialFieldClamp
  split_ifs with hd
  · intro h
    norm_num [h] at hd
  · exact one_ne_zero

@[simp] theorem norm_radialFieldClamp (d : ℚ_[p]) :
    ‖radialFieldClamp p d‖ = max 1 ‖d‖ := by
  unfold radialFieldClamp
  split_ifs with hd
  · exact (max_eq_right hd.le).symm
  · simpa using (max_eq_left (le_of_not_gt hd)).symm

/-- The division weight of the clamped scalar. -/
theorem norm_div_radialFieldClamp (u d : ℚ_[p]) :
    ‖u / radialFieldClamp p d‖ = ‖u‖ / max 1 ‖d‖ := by
  rw [norm_div, norm_radialFieldClamp]

/-- Equivalent quotient-of-norms form used in coordinate estimates. -/
theorem div_norm_radialFieldClamp (u d : ℚ_[p]) :
    ‖u‖ / ‖radialFieldClamp p d‖ = ‖u / radialFieldClamp p d‖ := norm_div _ _ |>.symm

end PadicHua
