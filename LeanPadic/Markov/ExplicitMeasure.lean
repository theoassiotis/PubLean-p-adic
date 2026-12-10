module

public import LeanPadic.Markov.PartitionLaw

/-! The discrete candidate in Theorem 1.8: its probability, support and atoms.
These statements do not yet identify it as an ergodic decomposition. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem partitionLaw_singleton (s : ℝ) (lam : Partition) :
    partitionLaw p s {lam} = ENNReal.ofReal (partitionWeight p s lam) := by
  let : Countable Partition := partition_countable
  simp only [partitionLaw, Measure.sum_apply _ (measurableSet_singleton _),
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [tsum_eq_single lam]
  · simp
  · intro mu hmu
    simp [Set.indicator_of_notMem, hmu]

theorem deltaZero_measurableSet : MeasurableSet deltaZero := by
  let : Countable Partition := partition_countable
  rw [← range_partitionParameter]
  exact (Set.countable_range _).measurableSet

theorem explicitDecomposition_isProbabilityMeasure {s : ℝ} (hs : -1 < s) :
    IsProbabilityMeasure (explicitDecomposition p s) := by
  let : IsProbabilityMeasure (partitionLaw p s) := partitionLaw_isProbabilityMeasure p hs
  unfold explicitDecomposition
  infer_instance

omit [Fact p.Prime] in
theorem explicitDecomposition_support (s : ℝ) :
    explicitDecomposition p s deltaZeroᶜ = 0 := by
  rw [explicitDecomposition, Measure.map_apply partitionParameter_measurable
    deltaZero_measurableSet.compl]
  have hpre : partitionParameter ⁻¹' deltaZeroᶜ = ∅ := by
    rw [← range_partitionParameter]
    simp
  rw [hpre, measure_empty]

omit [Fact p.Prime] in
theorem explicitDecomposition_singleton (s : ℝ) (lam : Partition) :
    explicitDecomposition p s {partitionParameter lam} =
      ENNReal.ofReal (partitionWeight p s lam) := by
  rw [explicitDecomposition, Measure.map_apply partitionParameter_measurable
    (measurableSet_singleton _)]
  have hpre : partitionParameter ⁻¹' {partitionParameter lam} = {lam} := by
    ext mu
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact partitionParameter_injective.eq_iff
  rw [hpre, partitionLaw_singleton]

end PadicHua
