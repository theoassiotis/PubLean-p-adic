module

public import LeanPadic.FiniteHua.ProbabilityFromWeights

/-! Actual singular-spectrum events are sums of the proved finite Hua masses.
No arbitrary integer selector is introduced on the null singular locus. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem finiteHua_singular_event_tsum {s : ℝ} (hs : -1 < s) (N : ℕ)
    (A : Set (DeltaN N)) :
    finiteHua p s N ((singularNumbers p N) ⁻¹' A) =
      ∑' k : IntegerSpectrum N, if integerSpectrumParameter k ∈ A then
        ENNReal.ofReal (finiteSingularWeight p s N k) else 0 := by
  let B := (singularNumbers p N) ⁻¹' A
  let S : IntegerSpectrum N → Set (FinMat p N) :=
    fun k => {Z | singularWitness p Z (integerSpectrumParameter k)}
  have hB : MeasurableSet B :=
    (Set.to_countable A).measurableSet.preimage (measurable_singularNumbers p N)
  have hmeas (k : IntegerSpectrum N) : MeasurableSet (S k ∩ B) :=
    (singularStrataMeasurable p N _).inter hB
  have hfull : ∀ᵐ Z ∂finiteHua p s N, Z.det ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using finiteHua_det_zero p s N
  have hset : (⋃ k, S k ∩ B) =ᵐ[finiteHua p s N] B := by
    filter_upwards [hfull] with Z hZ
    apply propext
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      exact hk.2
    · intro h
      have hcov : Z ∈ ⋃ k, S k := by
        change Z ∈ ⋃ k : IntegerSpectrum N,
          {Z | singularWitness p Z (integerSpectrumParameter k)}
        rw [iUnion_integerSingularStrata]
        exact hZ
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hcov
      exact Set.mem_iUnion.mpr ⟨k, hk, h⟩
  have hdisj : Pairwise (fun k l : IntegerSpectrum N => Disjoint (S k ∩ B) (S l ∩ B)) := by
    intro k l hkl
    exact (pairwiseDisjoint_integerSingularStrata p N hkl).mono
      Set.inter_subset_left Set.inter_subset_left
  rw [← measure_congr hset, measure_iUnion hdisj hmeas]
  apply tsum_congr
  intro k
  by_cases hk : integerSpectrumParameter k ∈ A
  · have hsub : S k ⊆ B := by
      intro Z hZ
      change singularNumbers p N Z ∈ A
      rwa [singularNumbers_eq_of_witness p Z _ hZ]
    rw [ite_eq_left hk, Set.inter_eq_left.mpr hsub]
    exact finiteSingularLaw31 p hs N k
  · have hempty : S k ∩ B = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro Z hZ
      apply hk
      have h := hZ.2
      change singularNumbers p N Z ∈ A at h
      rwa [singularNumbers_eq_of_witness p Z _ hZ.1] at h
    rw [hempty, measure_empty, ite_eq_right hk]

end PadicHua
