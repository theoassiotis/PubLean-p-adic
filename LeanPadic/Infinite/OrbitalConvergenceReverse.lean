module

public import LeanPadic.Infinite.OrbitalConvergence
public import LeanPadic.Infinite.OrbitalScalarBound
public import LeanPadic.Infinite.ParameterLawBoundedness
public import LeanPadic.Infinite.ParameterCompactness

/-! The reverse implication and corrected fixed-limit equivalence of Proposition 4.1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem paddedFiniteOrbitalMeasure_scalarTail {N : ℕ} (k : DeltaN N) (M : ℤ) :
    paddedFiniteOrbitalMeasure p k (sourceScalarTail p M) =
      projectedFiniteOrbitalMeasure p 1 k {Z | (p : ℝ) ^ M < ‖Z 0 0‖} := by
  rw [← paddedFiniteOrbitalMeasure_corner p k 1,
    Measure.map_apply (measurable_corner p 1) (by measurability)]
  rfl

/-- Any weakly convergent sequence of actual embedded orbitals has eventually bounded
finite exponents. The argument uses a genuine dimension-independent scalar tail bound. -/
theorem exists_eventually_finiteSpectrum_bound_of_tendsto_paddedOrbital
    (κ : (N : ℕ) → DeltaN N) (ν : ProbabilityMeasure (InfMat p))
    (hconv : Tendsto (fun N => (paddedFiniteOrbitalMeasure p (κ N)).toProbabilityMeasure)
      atTop (𝓝 ν)) :
    ∃ b : ℤ, ∀ᶠ N in atTop, ∀ j : Fin N, (κ N).val j ≤ (b : Exponent) := by
  let : HasOuterApproxClosed (InfMat p) :=
    inferInstanceAs (HasOuterApproxClosed (ℕ → ℕ → ℚ_[p]))
  obtain ⟨N0, δ, hδ, hscalar⟩ := exists_uniform_scalar_orbital_tail_lower_bound p
  obtain ⟨M, hM⟩ := ((tendsto_measure_closedScalarEntryTail p (ν : Measure (InfMat p))).eventually_lt_const hδ).exists
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv
    (isClosed_closedScalarEntryTail p M)
  have hevent : ∀ᶠ N in atTop,
      paddedFiniteOrbitalMeasure p (κ N) (closedScalarEntryTail p M) < δ :=
    eventually_lt_of_limsup_lt (hlimsup.trans_lt hM)
  refine ⟨(M : ℤ), ?_⟩
  filter_upwards [hevent, eventually_ge_atTop N0] with N hN hN0 j
  by_contra hj
  have hlow := hscalar N hN0 (κ N) (M : ℤ) ⟨j, lt_of_not_ge hj⟩
  rw [← paddedFiniteOrbitalMeasure_scalarTail] at hlow
  have hsub : sourceScalarTail p (M : ℤ) ⊆ closedScalarEntryTail p M := by
    intro Z hZ
    change (p : ℝ) ^ M ≤ ‖Z 0 0‖
    simpa only [sourceScalarTail, Set.mem_ofPred_eq, zpow_natCast] using hZ.le
  exact not_le_of_gt hN (hlow.trans (measure_mono hsub))

/-- Actual weak orbital convergence transfers to each finite IID corner model. -/
theorem tendsto_finiteIidSpectrumCornerLaw_of_paddedOrbital_tendsto
    (κ : (N : ℕ) → DeltaN N) (k : Delta)
    (hconv : Tendsto (fun N => (paddedFiniteOrbitalMeasure p (κ N)).toProbabilityMeasure)
      atTop (𝓝 (ergodicLaw p k).toProbabilityMeasure)) (L : ℕ) :
    Tendsto (fun N => (finiteIidSpectrumCornerLaw p (κ N) L).toProbabilityMeasure) atTop
      (𝓝 (((ergodicLaw p k).map (corner p L)).toProbabilityMeasure)) := by
  have : TopologicalSpace.PseudoMetrizableSpace (FinMat p L) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin L → Fin L → ℚ_[p]))
  have hproj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hconv (continuous_corner p L)
  have hp : Tendsto (fun N => (projectedFiniteOrbitalMeasure p L (κ N)).toProbabilityMeasure)
      atTop (𝓝 (((ergodicLaw p k).map (corner p L)).toProbabilityMeasure)) := by
    convert hproj using 1
    · funext N
      apply Subtype.ext
      exact (paddedFiniteOrbitalMeasure_corner p (κ N) L).symm
    · congr 1
  apply tendsto_probabilityMeasure_of_weak_approximation
    (fun N => finiteIidSpectrumCornerLaw p (κ N) L)
    (fun N => projectedFiniteOrbitalMeasure p L (κ N)) ((ergodicLaw p k).map (corner p L)) hp
  intro ε hε
  filter_upwards [projectedFiniteOrbitalMeasure_iid_uniform_event_limit p L hε] with N hN
  intro A hA
  exact (hN (κ N) A hA).2

/-- Weak convergence of actual padded finite orbitals forces weak convergence of the
actual source laws of their bottom-padded finite spectra. -/
theorem tendsto_ergodicLaw_finiteSpectrumParameter_of_paddedOrbital_tendsto
    (κ : (N : ℕ) → DeltaN N) (k : Delta)
    (hconv : Tendsto (fun N => (paddedFiniteOrbitalMeasure p (κ N)).toProbabilityMeasure)
      atTop (𝓝 (ergodicLaw p k).toProbabilityMeasure)) :
    Tendsto (fun N => (ergodicLaw p (finiteSpectrumParameter (κ N))).toProbabilityMeasure)
      atTop (𝓝 (ergodicLaw p k).toProbabilityMeasure) := by
  obtain ⟨b, hb⟩ := exists_eventually_finiteSpectrum_bound_of_tendsto_paddedOrbital p κ
    (ergodicLaw p k).toProbabilityMeasure hconv
  have htop : ∀ᶠ N in atTop, (finiteSpectrumParameter (κ N)).val 0 ≤ (b : Exponent) := by
    filter_upwards [hb] with N hN
    dsimp [finiteSpectrumParameter, paddedFiniteSpectrum]
    split_ifs with h
    · exact hN ⟨0, h⟩
    · exact bot_le
  apply tendsto_probabilityMeasure_of_corner_tendsto_of_common_compact p
    (fun N => (ergodicLaw p (finiteSpectrumParameter (κ N))).toProbabilityMeasure)
    (ergodicLaw p k).toProbabilityMeasure (isCompact_entryBound p ((p : ℝ) ^ b))
    (htop.mono (fun N hN => ergodicLaw_entryBound_compl p _ b hN))
  intro L hL
  convert tendsto_finiteIidSpectrumCornerLaw_of_paddedOrbital_tendsto p κ k hconv L using 1
  · funext N
    apply Subtype.ext
    exact ergodicLaw_finiteSpectrumParameter_corner p (κ N) L
  · congr 1

/-- Proposition 4.1, reverse: the specified actual source-law limit determines every
padded finite singular coordinate, including bottom-valued coordinates. -/
theorem tendsto_finiteSpectrumParameter_of_paddedOrbital_tendsto
    (κ : (N : ℕ) → DeltaN N) (k : Delta)
    (hconv : Tendsto (fun N => (paddedFiniteOrbitalMeasure p (κ N)).toProbabilityMeasure)
      atTop (𝓝 (ergodicLaw p k).toProbabilityMeasure)) :
    Tendsto (fun N => finiteSpectrumParameter (κ N)) atTop (𝓝 k) := by
  have hsource := tendsto_ergodicLaw_finiteSpectrumParameter_of_paddedOrbital_tendsto p κ k hconv
  apply tendsto_parameter_of_tendsto_ergodicLaw_of_eventually_bounded p _ k
    (exists_eventually_parameterTop_le_of_tendsto_ergodicLaw p _ k hsource) hsource

/-- The actual fixed-limit orbital equivalence, with the limiting source parameter fixed. -/
theorem tendsto_paddedFiniteOrbitalMeasure_iff (κ : (N : ℕ) → DeltaN N) (k : Delta) :
    Tendsto (fun N => (paddedFiniteOrbitalMeasure p (κ N)).toProbabilityMeasure) atTop
      (𝓝 (ergodicLaw p k).toProbabilityMeasure) ↔
      ∀ j, Tendsto (fun N => paddedFiniteSpectrum (κ N) j) atTop (𝓝 (k.val j)) := by
  constructor
  · intro h j
    exact (((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp
      (tendsto_finiteSpectrumParameter_of_paddedOrbital_tendsto p κ k h))
  · exact tendsto_paddedFiniteOrbitalMeasure p κ k

end PadicHua
