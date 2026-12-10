module

public import LeanPadic.Infinite.PartitionOrbitalLimit
public import LeanPadic.Infinite.FiniteTailContinuity

/-! Bottom-padding a genuine finite spectrum gives the same actual source law
as the finite independent rank-one model. Global source-law continuity then
supplies finite-model limits for arbitrary limiting parameters. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The finite spectrum embedded in the infinite parameter space by bottom padding. -/
def finiteSpectrumParameter {N : ℕ} (k : DeltaN N) : Delta :=
  ⟨fun j => paddedFiniteSpectrum k j, by
    intro i j hij
    change (if hj : j < N then k.val ⟨j, hj⟩ else ⊥) ≤
      (if hi : i < N then k.val ⟨i, hi⟩ else ⊥)
    split_ifs with hj hi
    · exact k.property hij
    · omega
    · exact bot_le
    · exact le_rfl⟩

@[simp] theorem finiteSpectrumParameter_apply {N : ℕ} (k : DeltaN N) (j : Fin N) :
    (finiteSpectrumParameter k).val j.val = k.val j := by
  simp [finiteSpectrumParameter, paddedFiniteSpectrum, j.isLt]

@[simp] theorem tailExponent_finiteSpectrumParameter {N : ℕ} (k : DeltaN N) :
    tailExponent (finiteSpectrumParameter k) = ⊥ := by
  apply le_bot_iff.mp
  have h := tailExponent_le_coordinate (finiteSpectrumParameter k) N
  simpa [finiteSpectrumParameter, paddedFiniteSpectrum] using h

/-- The actual infinite source series truncates exactly for a bottom-padded finite spectrum. -/
theorem randomEntry_finiteSpectrumParameter {N : ℕ} (k : DeltaN N) (ω : Noise p) (i j : ℕ) :
    randomEntry p (finiteSpectrumParameter k) ω i j =
      ∑ t : Fin N, diagEntry p (k.val t) * (ω (0, t.val, i) : ℚ_[p]) *
        (ω (1, t.val, j) : ℚ_[p]) := by
  unfold randomEntry
  rw [tailExponent_finiteSpectrumParameter]
  simp only [diagEntry_bot, zero_mul, add_zero]
  rw [tsum_eq_sum (L := .unconditional ℕ) (s := Finset.range N) (by
    intro n hn
    have hn' : ¬ n < N := by simpa using hn
    simp [finiteSpectrumParameter, paddedFiniteSpectrum, hn'])]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [finiteSpectrumParameter_apply]
  cases k.val t using WithBot.recBotCoe <;> simp

/-- The actual finite IID corner is exactly a corner of its bottom-padded source matrix. -/
theorem corner_randomEntry_finiteSpectrumParameter {N : ℕ} (k : DeltaN N)
    (ω : Noise p) (d : ℕ) :
    corner p d (randomEntry p (finiteSpectrumParameter k) ω) = finiteIidSpectrumCorner p k d ω := by
  funext i j
  exact randomEntry_finiteSpectrumParameter p k ω i.val j.val

/-- Equality of the two actual laws, without an asymptotic assumption. -/
theorem ergodicLaw_finiteSpectrumParameter_corner {N : ℕ} (k : DeltaN N) (d : ℕ) :
    (ergodicLaw p (finiteSpectrumParameter k)).map (corner p d) = finiteIidSpectrumCornerLaw p k d := by
  rw [ergodicLaw, Measure.map_map (measurable_corner p d)
    (randomEntry_measurable p (finiteSpectrumParameter k))]
  apply Measure.map_congr
  exact Eventually.of_forall (fun ω => corner_randomEntry_finiteSpectrumParameter p k ω d)

/-- Padded coordinate convergence is precisely convergence in the parameter topology. -/
theorem tendsto_finiteSpectrumParameter (κ : (N : ℕ) → DeltaN N) (k : Delta)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j) atTop (𝓝 (k.val j))) :
    Tendsto (fun N => finiteSpectrumParameter (κ N)) atTop (𝓝 k) := by
  apply tendsto_subtype_rng.mpr
  exact tendsto_pi_nhds.mpr hκ

/-- The genuine IID finite models converge weakly at every source parameter. -/
theorem tendsto_finiteIidSpectrumCornerLaw (κ : (N : ℕ) → DeltaN N) (k : Delta)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j) atTop (𝓝 (k.val j)))
    (d : ℕ) :
    Tendsto (fun N => (finiteIidSpectrumCornerLaw p (κ N) d).toProbabilityMeasure) atTop
      (𝓝 (((ergodicLaw p k).map (corner p d)).toProbabilityMeasure)) := by
  have hsource := ((continuous_ergodicLaw p).tendsto k).comp (tendsto_finiteSpectrumParameter κ k hκ)
  have hcorner := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hsource (continuous_corner p d)
  convert hcorner using 1
  · funext N
    apply Subtype.ext
    exact (ergodicLaw_finiteSpectrumParameter_corner p (κ N) d).symm
  · rfl

/-- A vanishing uniform measurable-event error preserves an actual weak limit. -/
theorem tendsto_probabilityMeasure_of_weak_approximation {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    (ρ σ : ℕ → Measure Ω) (ν : Measure Ω)
    [∀ N, IsProbabilityMeasure (ρ N)] [∀ N, IsProbabilityMeasure (σ N)] [IsProbabilityMeasure ν]
    (hσ : Tendsto (fun N => (σ N).toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    (herr : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop,
      ∀ A : Set Ω, MeasurableSet A → ρ N A ≤ σ N A + ε) :
    Tendsto (fun N => (ρ N).toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro A hA
  change limsup (fun N => ρ N A) atTop ≤ ν A
  have hs : limsup (fun N => σ N A) atTop ≤ ν A :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hσ hA
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  calc
    _ ≤ limsup (fun N => σ N A + (ε : ℝ≥0∞)) atTop :=
      limsup_le_limsup ((herr ε (by exact_mod_cast hε)).mono (fun N hN => hN A hA.measurableSet))
    _ = limsup (fun N => σ N A) atTop + ε :=
      limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ ν A + ε := add_le_add hs le_rfl

/-- The full forward orbital limit on every fixed square corner, for arbitrary
limiting source parameters, including finite and bottom tails. -/
theorem tendsto_projectedFiniteOrbitalMeasure (κ : (N : ℕ) → DeltaN N) (k : Delta)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j) atTop (𝓝 (k.val j)))
    (d : ℕ) :
    Tendsto (fun N => (projectedFiniteOrbitalMeasure p d (κ N)).toProbabilityMeasure) atTop
      (𝓝 (((ergodicLaw p k).map (corner p d)).toProbabilityMeasure)) := by
  have : TopologicalSpace.PseudoMetrizableSpace (FinMat p d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℚ_[p]))
  apply tendsto_probabilityMeasure_of_weak_approximation
    (fun N => projectedFiniteOrbitalMeasure p d (κ N))
    (fun N => finiteIidSpectrumCornerLaw p (κ N) d)
    ((ergodicLaw p k).map (corner p d))
    (tendsto_finiteIidSpectrumCornerLaw p κ k hκ d)
  intro ε hε
  filter_upwards [projectedFiniteOrbitalMeasure_iid_uniform_event_limit p d hε] with N hN
  intro A hA
  exact (hN (κ N) A hA).1

/-- Actual relational corner-spectrum convergence gives the full projected orbital limit. -/
theorem tendsto_projectedFiniteOrbitalMeasure_of_corner_convergence
    (Z : InfMat p) (k : Delta) (hZ : CornerSpectrumConverges p Z k) (d : ℕ) :
    Tendsto (fun N => (projectedFiniteOrbitalMeasure p d
      (singularNumbers p N (corner p N Z))).toProbabilityMeasure) atTop
      (𝓝 (((ergodicLaw p k).map (corner p d)).toProbabilityMeasure)) := by
  exact tendsto_projectedFiniteOrbitalMeasure p _ k (hZ.actual_padded_tendsto p) d

end PadicHua
