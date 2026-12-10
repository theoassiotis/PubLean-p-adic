module

public import LeanPadic.Infinite.BoundedSpectrum
public import LeanPadic.Infinite.ThresholdBoundary

/-! The actual source random matrix almost surely recovers its prescribed
parameter from corner singular numbers. This proves injectivity of the source
laws without assuming any ergodic classification theorem. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

private theorem recovery_exponent_eq_of_integer_cuts (x y : Exponent)
    (h : ∀ m : ℤ, ((m : Exponent) < x ↔ (m : Exponent) < y)) : x = y := by
  cases x using WithBot.recBotCoe with
  | bot =>
    cases y using WithBot.recBotCoe with
    | bot => rfl
    | coe y =>
      have hy := h (y - 1)
      simp only [not_lt_bot, WithBot.coe_lt_coe, false_iff] at hy
      omega
  | coe x =>
    cases y using WithBot.recBotCoe with
    | bot =>
      have hx := h (x - 1)
      simp only [not_lt_bot, WithBot.coe_lt_coe, iff_false] at hx
      omega
    | coe y =>
      have hx := h x
      have hy := h y
      simp only [WithBot.coe_lt_coe] at hx hy
      have heq : x = y := by omega
      exact congrArg (fun z : ℤ => (z : Exponent)) heq

/-- Finite threshold counts at and above the source tail, together with
arbitrarily many directions just below a finite tail, determine a regular limit. -/
theorem parameter_eq_of_eventual_threshold_recovery (Z : InfMat p) (k l : Delta)
    (hconst : ∀ j, ∀ᶠ N in atTop, cornerExponent p Z j N = l.val j)
    (hhigh : ∀ m : ℤ, tailExponent k ≤ (m : Exponent) →
      ∀ᶠ N in atTop, spectrumTailCount (singularNumbers p N (corner p N Z)) m =
        ({n : ℕ | (m : Exponent) < k.val n} : Set ℕ).ncard)
    (hlow : ∀ c : ℤ, tailExponent k = (c : Exponent) → ∀ L : ℕ,
      ∀ᶠ N in atTop, L ≤ spectrumTailCount (singularNumbers p N (corner p N Z)) (c - 1)) :
    l = k := by
  apply Subtype.ext
  funext j
  apply recovery_exponent_eq_of_integer_cuts
  intro m
  by_cases hm : tailExponent k ≤ (m : Exponent)
  · obtain ⟨r, hr⟩ := exists_spectrum_threshold_prefix_of_tail_le k m hm
    obtain ⟨N, hjN, hl, hN⟩ :=
      ((eventually_gt_atTop j).and ((hconst j).and (hhigh m hm))).exists
    have hcoord : (singularNumbers p N (corner p N Z)).val ⟨j, hjN⟩ = l.val j := by
      simpa only [cornerExponent, dite_eq_left hjN] using hl
    have hcut := index_lt_spectrumTailCount_iff (singularNumbers p N (corner p N Z)) m ⟨j, hjN⟩
    rw [hN, hcoord, ncard_spectrum_threshold k m r hr] at hcut
    exact hcut.symm.trans (hr j)
  · have htailj : tailExponent k ≤ k.val j :=
      csInf_le (OrderBot.bddBelow _) (Set.mem_range_self j)
    have hsource : (m : Exponent) < k.val j := (lt_of_not_ge hm).trans_le htailj
    have hlimit : (m : Exponent) < l.val j := by
      cases ht : tailExponent k using WithBot.recBotCoe with
      | bot => exact False.elim (hm (by simp [ht]))
      | coe c =>
        have hmc : m < c := by
          have h := lt_of_not_ge hm
          rw [ht] at h
          exact WithBot.coe_lt_coe.mp h
        obtain ⟨N, hjN, hl, hN⟩ :=
          ((eventually_gt_atTop j).and ((hconst j).and (hlow c ht (j + 1)))).exists
        have hcoord : (singularNumbers p N (corner p N Z)).val ⟨j, hjN⟩ = l.val j := by
          simpa only [cornerExponent, dite_eq_left hjN] using hl
        have hcut : ((c - 1 : ℤ) : Exponent) < l.val j := by
          rw [← hcoord]
          apply (index_lt_spectrumTailCount_iff _ (c - 1) ⟨j, hjN⟩).mp
          change j < _
          omega
        exact (WithBot.coe_le_coe.mpr (show m ≤ c - 1 by omega)).trans_lt hcut
    exact iff_of_true hlimit hsource

/-- The measured source series recovers its prescribed parameter almost surely. -/
theorem ae_boundedCornerSpectrum_randomEntry_eq (k : Delta) :
    ∀ᵐ ω ∂noiseLaw p, boundedCornerSpectrum p (randomEntry p k ω) = k := by
  have hlow : ∀ᵐ ω ∂noiseLaw p, ∀ c : ℤ, tailExponent k = (c : Exponent) → ∀ L : ℕ,
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → L ≤
        spectrumTailCount (singularNumbers p N (corner p N (randomEntry p k ω))) (c - 1) := by
    apply ae_all_iff.mpr
    intro c
    by_cases hc : tailExponent k = (c : Exponent)
    · exact (ae_all_eventually_spectrumTailCount_ge_finite_tail p k c hc).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => False.elim (hc h))
  filter_upwards [ae_all_eventually_spectrumTailCount_eq_threshold_of_tail_le p k, hlow]
    with ω hhigh hlow
  apply parameter_eq_of_eventual_threshold_recovery p (randomEntry p k ω) k
  · exact (boundedCornerSpectrum_spec p (randomEntry_mem_boundedMonotoneCorners p k ω)).2
  · intro m hm
    exact eventually_atTop.mpr (hhigh m hm)
  · intro c hc L
    exact eventually_atTop.mpr (hlow c hc L)

/-- The exact relational corner convergence holds at the source parameter. -/
theorem ae_randomEntry_cornerSpectrumConverges_parameter (k : Delta) :
    ∀ᵐ ω ∂noiseLaw p, CornerSpectrumConverges p (randomEntry p k ω) k := by
  filter_upwards [ae_boundedCornerSpectrum_randomEntry_eq p k] with ω hω
  have h := randomEntry_cornerSpectrumConverges p k ω
  rwa [hω] at h

/-- The measurable actual corner-spectrum selector separates the source laws. -/
theorem ergodicLaw_map_boundedCornerSpectrum (k : Delta) :
    (ergodicLaw p k).map (boundedCornerSpectrum p) = Measure.dirac k := by
  rw [ergodicLaw, Measure.map_map (measurable_boundedCornerSpectrum p) (randomEntry_measurable p k)]
  calc
    _ = (noiseLaw p).map (fun _ => k) :=
      Measure.map_congr (ae_boundedCornerSpectrum_randomEntry_eq p k)
    _ = Measure.dirac k := by simp

/-- Under each actual source law, the relational spectrum limit is
almost surely its prescribed source parameter. -/
theorem ergodicLaw_ae_cornerSpectrumConverges_parameter (k : Delta) :
    ∀ᵐ Z ∂ergodicLaw p k, CornerSpectrumConverges p Z k := by
  have hdirac : ∀ᵐ l ∂(ergodicLaw p k).map (boundedCornerSpectrum p), l = k := by
    rw [ergodicLaw_map_boundedCornerSpectrum]
    simp
  have hset : MeasurableSet {l : Delta | l = k} := by measurability
  have hsel := (ae_map_iff (measurable_boundedCornerSpectrum p).aemeasurable hset).mp hdirac
  filter_upwards [ergodicLaw_ae_cornerSpectrumConverges p k, hsel] with Z hZ hsel
  rwa [hsel] at hZ

/-- Distinct source parameters have distinct actual matrix laws. -/
theorem ergodicLaw_injective : Function.Injective (ergodicLaw p) := by
  intro k l h
  have hm := congrArg (fun μ : Measure (InfMat p) => μ.map (boundedCornerSpectrum p)) h
  rw [ergodicLaw_map_boundedCornerSpectrum, ergodicLaw_map_boundedCornerSpectrum] at hm
  exact MeasureTheory.injective_dirac hm

end PadicHua
