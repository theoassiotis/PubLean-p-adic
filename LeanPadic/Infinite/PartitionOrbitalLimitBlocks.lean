module

public import LeanPadic.Infinite.PartitionOrbitalLimitNoise

/-! Concrete disjoint latent blocks of the finite independent rank-one model. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

def partitionSignalCorner (lam : Partition) (d : ℕ) (ω : Noise p) : FinMat p d :=
  fun i j => ∑ t : Fin (partitionLength lam), diagEntry p ((lam.val t.val : ℤ) : Exponent) *
    (ω (0, t.val, i.val) : ℚ_[p]) * (ω (1, t.val, j.val) : ℚ_[p])

theorem measurable_partitionSignalCorner (lam : Partition) (d : ℕ) :
    Measurable (partitionSignalCorner p lam d) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold partitionSignalCorner
  fun_prop

theorem partitionSignalCorner_mask (lam : Partition) (d : ℕ) (ω : Noise p) :
    partitionSignalCorner p lam d (partitionNoiseMask p (partitionLatentPrefix (partitionLength lam)) ω) =
      partitionSignalCorner p lam d ω := by
  funext i j
  unfold partitionSignalCorner
  apply Finset.sum_congr rfl
  intro t ht
  have h0 : (0, t.val, i.val) ∈ partitionLatentPrefix (partitionLength lam) := ⟨by norm_num, t.isLt⟩
  have h1 : (1, t.val, j.val) ∈ partitionLatentPrefix (partitionLength lam) := ⟨by norm_num, t.isLt⟩
  simp only [partitionNoiseMask, ite_eq_left h0, ite_eq_left h1]

/-- Integral remainder after the fixed positive and zero blocks. -/
def partitionIntegralTail {r L T : ℕ} (k : DeltaN ((r + L) + T))
    (hk : ∀ t : Fin T, k.val (t.natAdd (r + L)) ≤ 0) (d : ℕ) (ω : Noise p) :
    Fin d → Fin d → ℤ_[p] :=
  fun i j => ∑ t : Fin T, integralSpectrumCoefficient p (k.val (t.natAdd (r + L))) (hk t) *
    ω (0, (t.natAdd (r + L)).val, i.val) * ω (1, (t.natAdd (r + L)).val, j.val)

theorem measurable_partitionIntegralTail {r L T : ℕ} (k : DeltaN ((r + L) + T))
    (hk : ∀ t : Fin T, k.val (t.natAdd (r + L)) ≤ 0) (d : ℕ) :
    Measurable (partitionIntegralTail p k hk d) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold partitionIntegralTail
  fun_prop

theorem partitionIntegralTail_mask {r L T : ℕ} (k : DeltaN ((r + L) + T))
    (hk : ∀ t : Fin T, k.val (t.natAdd (r + L)) ≤ 0) (d : ℕ) (ω : Noise p) :
    partitionIntegralTail p k hk d (partitionNoiseMask p (partitionLatentTail (r + L)) ω) =
      partitionIntegralTail p k hk d ω := by
  funext i j
  unfold partitionIntegralTail
  apply Finset.sum_congr rfl
  intro t ht
  have h0 : (0, (t.natAdd (r + L)).val, i.val) ∈ partitionLatentTail (r + L) :=
    ⟨by norm_num, by simp⟩
  have h1 : (1, (t.natAdd (r + L)).val, j.val) ∈ partitionLatentTail (r + L) :=
    ⟨by norm_num, by simp⟩
  simp only [partitionNoiseMask, ite_eq_left h0, ite_eq_left h1]

/-- Literal three-block decomposition of the actual independent finite model. -/
theorem finiteIidSpectrumCorner_partition_blocks {L T : ℕ} (lam : Partition)
    (k : DeltaN ((partitionLength lam + L) + T))
    (hhi : ∀ i, i.val < partitionLength lam → k.val i = ((lam.val i.val : ℤ) : Exponent))
    (hzero : ∀ i, partitionLength lam ≤ i.val → i.val < partitionLength lam + L → k.val i = 0)
    (hlo : ∀ t : Fin T, k.val (t.natAdd (partitionLength lam + L)) ≤ 0)
    (d : ℕ) (ω : Noise p) :
    finiteIidSpectrumCorner p k d ω = partitionSignalCorner p lam d ω +
      Matrix.of (fun i j => ((partitionZeroBlock p d (partitionLength lam) L ω i j +
        partitionIntegralTail p k hlo d ω i j : ℤ_[p]) : ℚ_[p])) := by
  funext i j
  change finiteIidSpectrumCorner p k d ω i j = partitionSignalCorner p lam d ω i j +
    ((partitionZeroBlock p d (partitionLength lam) L ω i j +
      partitionIntegralTail p k hlo d ω i j : ℤ_[p]) : ℚ_[p])
  unfold finiteIidSpectrumCorner partitionSignalCorner partitionZeroBlock rankOneNoiseRectangle
    partitionNoiseShift partitionIntegralTail
  simp only [PadicInt.coe_add, PadicInt.coe_sum, PadicInt.coe_mul, coe_integralSpectrumCoefficient]
  rw [Fin.sum_univ_add, Fin.sum_univ_add, add_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    rw [hhi _ (by simp)]
    rfl
  · congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [hzero _ (by simp) (by simp)]
    simp [diagEntry, Nat.add_comm]

end PadicHua
