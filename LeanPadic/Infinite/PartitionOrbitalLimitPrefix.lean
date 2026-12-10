module

public import LeanPadic.Partition.Stability
public import LeanPadic.Singular.RankPerturbation
public import LeanPadic.Infinite.PositiveSpectrum
public import LeanPadic.Infinite.RankOneAbsorption
public import LeanPadic.Infinite.RankOneLimitNoise

/-! Exact high-prefix and long zero-block structure for spectra converging to
a partition parameter. This includes empty partitions and bottom-valued tails. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Any prescribed finite zero block follows the exact positive partition prefix
in all sufficiently large approximating spectra. The remaining coefficients are integral. -/
theorem partition_spectrum_zero_block_eventually (κ : (N : ℕ) → DeltaN N) (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) (L : ℕ) :
    ∀ᶠ N in atTop, partitionLength lam + L < N ∧
      (∀ i : Fin N, i.val < partitionLength lam →
        (κ N).val i = ((lam.val i.val : ℤ) : Exponent)) ∧
      (∀ i : Fin N, partitionLength lam ≤ i.val → i.val < partitionLength lam + L →
        (κ N).val i = 0) ∧
      (∀ i : Fin N, partitionLength lam ≤ i.val → (κ N).val i ≤ 0) := by
  filter_upwards [finite_spectrum_prefix_stable κ lam hκ (partitionLength lam + L)]
    with N hN
  have hp (i : Fin N) (hi : i.val ≤ partitionLength lam + L) :
      (κ N).val i = ((lam.val i.val : ℤ) : Exponent) := by
    simpa only [paddedFiniteSpectrum, dite_eq_left i.isLt, partitionParameter] using hN.2 i.val hi
  have hrN : partitionLength lam < N := by omega
  have hz : (κ N).val ⟨partitionLength lam, hrN⟩ = 0 := by
    rw [hp _ (by simp)]
    simp only [partition_zero_of_length_le lam _ le_rfl, Int.natCast_zero, WithBot.coe_zero]
  refine ⟨hN.1, ?_, ?_, ?_⟩
  · intro i hi
    exact hp i (by omega)
  · intro i hi hL
    rw [hp i (by omega)]
    simp only [partition_zero_of_length_le lam _ hi, Int.natCast_zero, WithBot.coe_zero]
  · intro i hi
    exact ((κ N).property (show (⟨partitionLength lam, hrN⟩ : Fin N) ≤ i from hi)).trans hz.le

/-- Each nonpositive singular coefficient is an actual p-adic integer. -/
def integralSpectrumCoefficient (e : Exponent) (he : e ≤ 0) : ℤ_[p] :=
  ⟨diagEntry p e, by
    change ‖diagEntry p e‖ ≤ 1
    apply le_of_not_gt
    intro h
    have hh := (one_lt_norm_scaled_diagEntry_iff p 0 e).mp (by simpa using h)
    exact (not_lt_of_ge he) hh⟩

@[simp] theorem coe_integralSpectrumCoefficient (e : Exponent) (he : e ≤ 0) :
    (integralSpectrumCoefficient p e he : ℚ_[p]) = diagEntry p e := rfl

/-- The finite independent-entry rank-one corner model associated with a spectrum. -/
def finiteIidSpectrumCorner {N : ℕ} (k : DeltaN N) (d : ℕ) (ω : Noise p) : FinMat p d :=
  fun i j => ∑ t : Fin N, diagEntry p (k.val t) * (ω (0, t.val, i.val) : ℚ_[p]) *
    (ω (1, t.val, j.val) : ℚ_[p])

theorem measurable_finiteIidSpectrumCorner {N : ℕ} (k : DeltaN N) (d : ℕ) :
    Measurable (finiteIidSpectrumCorner p k d) := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold finiteIidSpectrumCorner
  fun_prop

/-- Its actual law uses the independent source coordinates. -/
def finiteIidSpectrumCornerLaw {N : ℕ} (k : DeltaN N) (d : ℕ) : Measure (FinMat p d) :=
  (noiseLaw p).map (finiteIidSpectrumCorner p k d)

instance finiteIidSpectrumCornerLaw_isProbabilityMeasure {N : ℕ} (k : DeltaN N) (d : ℕ) :
    IsProbabilityMeasure (finiteIidSpectrumCornerLaw p k d) := by
  unfold finiteIidSpectrumCornerLaw
  infer_instance

end PadicHua
