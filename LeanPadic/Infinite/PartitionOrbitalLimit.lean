module

public import LeanPadic.Infinite.PartitionOrbitalLimitEvents
public import LeanPadic.Infinite.OrbitalMixtureConvergence
public import LeanPadic.Infinite.OrbitalIidComparison

/-! Finite independent rank-one models approaching a partition parameter
converge on each fixed corner uniformly over all measurable events. The proof
uses an actual long zero block, genuine disjoint-coordinate independence, and
Haar absorption of the integral remainder. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The actual finite model's error is bounded solely by failure of the zero
block to contain a unit frame, uniformly over its integral remainder. -/
theorem finiteIidSpectrumCorner_partition_event_bound {L T : ℕ} (lam : Partition)
    (k : DeltaN ((partitionLength lam + L) + T))
    (hhi : ∀ i, i.val < partitionLength lam → k.val i = ((lam.val i.val : ℤ) : Exponent))
    (hzero : ∀ i, partitionLength lam ≤ i.val → i.val < partitionLength lam + L → k.val i = 0)
    (hlo : ∀ t : Fin T, k.val (t.natAdd (partitionLength lam + L)) ≤ 0)
    (d : ℕ) (A : Set (FinMat p d)) (hA : MeasurableSet A) :
    finiteIidSpectrumCornerLaw p k d A ≤
        (ergodicLaw p (partitionParameter lam)).map (corner p d) A +
          rankOneRectangleHaar p L d (rankOneUnitFrame p d L)ᶜ ∧
      (ergodicLaw p (partitionParameter lam)).map (corner p d) A ≤
        finiteIidSpectrumCornerLaw p k d A +
          rankOneRectangleHaar p L d (rankOneUnitFrame p d L)ᶜ := by
  have h := partitionSignal_zeroBlock_tail_event_bound p lam d L
    (partitionIntegralTail p k hlo d) (measurable_partitionIntegralTail p k hlo d)
    (partitionIntegralTail_mask p k hlo d) A hA
  rw [partitionSignalHaarLaw_eq_ergodicLaw_corner] at h
  have hmap : (noiseLaw p).map (fun ω => partitionSignalCorner p lam d ω +
      partitionIntegralInclusion p d (partitionZeroBlock p d (partitionLength lam) L ω +
        partitionIntegralTail p k hlo d ω)) = finiteIidSpectrumCornerLaw p k d := by
    apply Measure.map_congr
    apply Eventually.of_forall
    intro ω
    exact (finiteIidSpectrumCorner_partition_blocks p lam k hhi hzero hlo d ω).symm
  rwa [hmap] at h

/-- Coordinatewise convergence to a partition gives genuine fixed-corner
convergence uniformly over every measurable matrix event. -/
theorem finiteIidSpectrumCornerLaw_partition_uniform_event_limit
    (κ : (N : ℕ) → DeltaN N) (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) (d : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Set (FinMat p d), MeasurableSet A →
      finiteIidSpectrumCornerLaw p (κ N) d A ≤
          (ergodicLaw p (partitionParameter lam)).map (corner p d) A + ε ∧
        (ergodicLaw p (partitionParameter lam)).map (corner p d) A ≤
          finiteIidSpectrumCornerLaw p (κ N) d A + ε := by
  obtain ⟨L, hL⟩ := ((tendsto_rankOne_badFrame p d).eventually (Iio_mem_nhds hε)).exists
  filter_upwards [partition_spectrum_zero_block_eventually κ lam hκ L] with N hN
  intro A hA
  obtain ⟨T, hT⟩ := Nat.exists_eq_add_of_le (le_of_lt hN.1)
  subst N
  have hlo : ∀ t : Fin T, (κ ((partitionLength lam + L) + T)).val
      (t.natAdd (partitionLength lam + L)) ≤ 0 := by
    intro t
    apply hN.2.2.2
    simp
    omega
  have h := finiteIidSpectrumCorner_partition_event_bound p lam _ hN.2.1 hN.2.2.1 hlo d A hA
  exact ⟨h.1.trans (add_le_add le_rfl hL.le), h.2.trans (add_le_add le_rfl hL.le)⟩

/-- The actual independent finite models converge weakly on every fixed corner. -/
theorem tendsto_finiteIidSpectrumCornerLaw_partition
    (κ : (N : ℕ) → DeltaN N) (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) (d : ℕ) :
    Tendsto (fun N => (finiteIidSpectrumCornerLaw p (κ N) d).toProbabilityMeasure) atTop
      (𝓝 (((ergodicLaw p (partitionParameter lam)).map (corner p d)).toProbabilityMeasure)) := by
  apply tendsto_probabilityMeasure_of_uniform_event_bounds
  intro ε hε
  exact finiteIidSpectrumCornerLaw_partition_uniform_event_limit p κ lam hκ d hε

/-- The actual compact-GL orbital corners converge uniformly over measurable
events whenever the source finite spectra approach a partition parameter. -/
theorem projectedFiniteOrbitalMeasure_partition_uniform_event_limit
    (κ : (N : ℕ) → DeltaN N) (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) (d : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Set (FinMat p d), MeasurableSet A →
      projectedFiniteOrbitalMeasure p d (κ N) A ≤
          (ergodicLaw p (partitionParameter lam)).map (corner p d) A + ε ∧
        (ergodicLaw p (partitionParameter lam)).map (corner p d) A ≤
          projectedFiniteOrbitalMeasure p d (κ N) A + ε := by
  have hhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [projectedFiniteOrbitalMeasure_iid_uniform_event_limit p d hhalf,
    finiteIidSpectrumCornerLaw_partition_uniform_event_limit p κ lam hκ d hhalf]
    with N horb hiid A hA
  have ho := horb (κ N) A hA
  have hi := hiid A hA
  constructor
  · calc
      _ ≤ finiteIidSpectrumCornerLaw p (κ N) d A + ε / 2 := ho.1
      _ ≤ ((ergodicLaw p (partitionParameter lam)).map (corner p d) A + ε / 2) + ε / 2 :=
        add_le_add hi.1 le_rfl
      _ = _ := by rw [add_assoc, ENNReal.add_halves]
  · calc
      _ ≤ finiteIidSpectrumCornerLaw p (κ N) d A + ε / 2 := hi.2
      _ ≤ (projectedFiniteOrbitalMeasure p d (κ N) A + ε / 2) + ε / 2 :=
        add_le_add ho.2 le_rfl
      _ = _ := by rw [add_assoc, ENNReal.add_halves]

/-- The required genuine orbital weak limit on every fixed square corner. -/
theorem tendsto_projectedFiniteOrbitalMeasure_partition
    (κ : (N : ℕ) → DeltaN N) (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) (d : ℕ) :
    Tendsto (fun N => (projectedFiniteOrbitalMeasure p d (κ N)).toProbabilityMeasure) atTop
      (𝓝 (((ergodicLaw p (partitionParameter lam)).map (corner p d)).toProbabilityMeasure)) := by
  apply tendsto_probabilityMeasure_of_uniform_event_bounds
  intro ε hε
  exact projectedFiniteOrbitalMeasure_partition_uniform_event_limit p κ lam hκ d hε

/-- Relational convergence already identifies the actual unique finite singular numbers. -/
theorem CornerSpectrumConverges.actual_padded_tendsto {Z : InfMat p} {k : Delta}
    (hZ : CornerSpectrumConverges p Z k) (j : ℕ) :
    Tendsto (fun N => paddedFiniteSpectrum (singularNumbers p N (corner p N Z)) j)
      atTop (𝓝 (k.val j)) := by
  obtain ⟨κ, hκ, hlim⟩ := hZ
  have heq (N : ℕ) : κ N = singularNumbers p N (corner p N Z) :=
    (singularNumbers_eq_of_witness p _ _ (hκ N)).symm
  simpa only [heq, paddedFiniteSpectrum] using hlim j

/-- The actual orbital-corner limit needed on a matrix with partition spectrum. -/
theorem tendsto_projectedFiniteOrbitalMeasure_of_partition_corner_convergence
    (Z : InfMat p) (lam : Partition) (hZ : CornerSpectrumConverges p Z (partitionParameter lam))
    (d : ℕ) :
    Tendsto (fun N => (projectedFiniteOrbitalMeasure p d
      (singularNumbers p N (corner p N Z))).toProbabilityMeasure) atTop
      (𝓝 (((ergodicLaw p (partitionParameter lam)).map (corner p d)).toProbabilityMeasure)) := by
  exact tendsto_projectedFiniteOrbitalMeasure_partition p _ lam
    (hZ.actual_padded_tendsto p) d

end PadicHua
