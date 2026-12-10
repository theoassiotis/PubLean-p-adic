module

public import LeanPadic.Infinite.PartitionOrbitalLimitPrefix

/-! Genuine independence and shifted rank-one blocks in the noise law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

def partitionNoiseMask (S : Set NoiseIndex) (ω : Noise p) : Noise p :=
  fun t => if t ∈ S then ω t else 0

theorem measurable_partitionNoiseMask (S : Set NoiseIndex) : Measurable (partitionNoiseMask p S) := by
  apply Measurable.of_eval
  intro t
  unfold partitionNoiseMask
  split_ifs <;> fun_prop

/-- Disjoint coordinate masks of the actual product noise are independent. -/
theorem partitionNoiseMask_indep (S T : Set NoiseIndex) (hST : Disjoint S T) :
    IndepFun (partitionNoiseMask p S) (partitionNoiseMask p T) (noiseLaw p) := by
  have hind : iIndepFun (fun i (ω : Noise p) => ω i) (noiseLaw p) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have h := hind.indepFun_set S T hST (fun _ => measurable_pi_apply _)
  have hS : Measurable (fun x : S → ℤ_[p] => fun t : NoiseIndex =>
      if h : t ∈ S then x ⟨t, h⟩ else 0) := by
    apply Measurable.of_eval
    intro t
    split_ifs <;> fun_prop
  have hT : Measurable (fun x : T → ℤ_[p] => fun t : NoiseIndex =>
      if h : t ∈ T then x ⟨t, h⟩ else 0) := by
    apply Measurable.of_eval
    intro t
    split_ifs <;> fun_prop
  exact h.comp hS hT

/-- Measurable functions supported on disjoint coordinate masks are independent. -/
theorem partitionNoise_indep_of_masks {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (S T : Set NoiseIndex) (hST : Disjoint S T) (F : Noise p → α) (G : Noise p → β)
    (hF : Measurable F) (hG : Measurable G)
    (hFS : ∀ ω, F (partitionNoiseMask p S ω) = F ω)
    (hGT : ∀ ω, G (partitionNoiseMask p T ω) = G ω) : IndepFun F G (noiseLaw p) := by
  have h := (partitionNoiseMask_indep p S T hST).comp hF hG
  exact h.congr (Eventually.of_forall hFS) (Eventually.of_forall hGT)

/-- Shift the latent summand index; injective coordinate selection preserves product Haar. -/
def partitionNoiseShift (r : ℕ) (ω : Noise p) : Noise p :=
  fun t => ω (t.1, t.2.1 + r, t.2.2)

theorem noiseLaw_map_partitionNoiseShift (r : ℕ) :
    (noiseLaw p).map (partitionNoiseShift p r) = noiseLaw p := by
  apply Measure.map_infinitePi_infinitePi_of_inj
  intro a b h
  change (a.1, a.2.1 + r, a.2.2) = (b.1, b.2.1 + r, b.2.2) at h
  apply Prod.ext
  · have hh := congrArg (fun t : NoiseIndex => t.1) h
    exact hh
  · apply Prod.ext
    · have h' := congrArg (fun t : NoiseIndex => t.2.1) h
      simp only at h'
      omega
    · have hh := congrArg (fun t : NoiseIndex => t.2.2) h
      exact hh

/-- An unweighted rank-one block starting after a fixed latent prefix. -/
def partitionZeroBlock (d r L : ℕ) (ω : Noise p) : Fin d → Fin d → ℤ_[p] :=
  rankOneNoiseRectangle p d d L (partitionNoiseShift p r ω)

theorem measurable_partitionZeroBlock (d r L : ℕ) : Measurable (partitionZeroBlock p d r L) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold partitionZeroBlock rankOneNoiseRectangle partitionNoiseShift
  fun_prop

theorem noiseLaw_map_partitionZeroBlock (d r L : ℕ) :
    (noiseLaw p).map (partitionZeroBlock p d r L) = rankOneRectangleLaw p d d L := by
  change (noiseLaw p).map (rankOneNoiseRectangle p d d L ∘ partitionNoiseShift p r) = _
  rw [← Measure.map_map (by fun_prop [rankOneNoiseRectangle]) (by fun_prop [partitionNoiseShift]),
    noiseLaw_map_partitionNoiseShift, noiseLaw_map_rankOneNoiseRectangle]

/-- Keeping a larger coordinate mask preserves every function supported on a smaller one. -/
theorem partitionNoiseMask_support_mono {α : Type*} (F : Noise p → α)
    (S T : Set NoiseIndex) (hST : S ⊆ T)
    (hF : ∀ ω, F (partitionNoiseMask p S ω) = F ω) :
    ∀ ω, F (partitionNoiseMask p T ω) = F ω := by
  intro ω
  rw [← hF (partitionNoiseMask p T ω)]
  have hm : partitionNoiseMask p S (partitionNoiseMask p T ω) = partitionNoiseMask p S ω := by
    funext t
    by_cases h : t ∈ S
    · simp [partitionNoiseMask, h, hST h]
    · simp [partitionNoiseMask, h]
  rw [hm, hF]

def partitionLatentPrefix (r : ℕ) : Set NoiseIndex := {t | t.1 ≠ 2 ∧ t.2.1 < r}
def partitionLatentTail (r : ℕ) : Set NoiseIndex := {t | t.1 ≠ 2 ∧ r ≤ t.2.1}
def partitionLatentBlock (r L : ℕ) : Set NoiseIndex :=
  {t | t.1 ≠ 2 ∧ r ≤ t.2.1 ∧ t.2.1 < r + L}

theorem partitionZeroBlock_mask (d r L : ℕ) (ω : Noise p) :
    partitionZeroBlock p d r L (partitionNoiseMask p (partitionLatentBlock r L) ω) =
      partitionZeroBlock p d r L ω := by
  funext i j
  unfold partitionZeroBlock rankOneNoiseRectangle partitionNoiseShift
  apply Finset.sum_congr rfl
  intro t ht
  have h0 : (0, t.val + r, i.val) ∈ partitionLatentBlock r L := by
    simp only [partitionLatentBlock, Set.mem_ofPred_eq]
    exact ⟨by decide, by omega, by have := t.isLt; omega⟩
  have h1 : (1, t.val + r, j.val) ∈ partitionLatentBlock r L := by
    simp only [partitionLatentBlock, Set.mem_ofPred_eq]
    exact ⟨by decide, by omega, by have := t.isLt; omega⟩
  simp only [partitionNoiseMask, ite_eq_left h0, ite_eq_left h1]

/-- The actual long unweighted block is independent of every measurable
integral remainder using only later latent coordinates. -/
theorem partitionZeroBlock_indep_tail {α : Type*} [MeasurableSpace α]
    (d r L : ℕ) (V : Noise p → α) (hV : Measurable V)
    (hmask : ∀ ω, V (partitionNoiseMask p (partitionLatentTail (r + L)) ω) = V ω) :
    IndepFun (partitionZeroBlock p d r L) V (noiseLaw p) := by
  apply partitionNoise_indep_of_masks p (partitionLatentBlock r L) (partitionLatentTail (r + L))
    _ _ _ (measurable_partitionZeroBlock p d r L) hV (partitionZeroBlock_mask p d r L) hmask
  apply Set.disjoint_left.mpr
  intro t hs ht
  exact (not_lt_of_ge ht.2) hs.2.2

/-- Exact convolution law of the actual zero block and its later integral remainder. -/
theorem noiseLaw_map_zeroBlock_add_tail (d r L : ℕ)
    (V : Noise p → Fin d → Fin d → ℤ_[p]) (hV : Measurable V)
    (hmask : ∀ ω, V (partitionNoiseMask p (partitionLatentTail (r + L)) ω) = V ω) :
    (noiseLaw p).map (fun ω => partitionZeroBlock p d r L ω + V ω) =
      ((rankOneRectangleLaw p d d L).prod ((noiseLaw p).map V)).map
        (fun xy => xy.1 + xy.2) := by
  rw [← noiseLaw_map_partitionZeroBlock p d r L,
    ← IndepFun.map_prod_eq_prod_map_map
      (measurable_partitionZeroBlock p d r L).aemeasurable hV.aemeasurable
      (partitionZeroBlock_indep_tail p d r L V hV hmask),
    Measure.map_map measurable_add
      ((measurable_partitionZeroBlock p d r L).prodMk hV)]
  rfl

/-- Uniform event error for the actual zero block plus any supported integral tail. -/
theorem partitionZeroBlock_add_tail_event_bound (d r L : ℕ)
    (V : Noise p → Fin d → Fin d → ℤ_[p]) (hV : Measurable V)
    (hmask : ∀ ω, V (partitionNoiseMask p (partitionLatentTail (r + L)) ω) = V ω)
    (A : Set (Fin d → Fin d → ℤ_[p])) (hA : MeasurableSet A) :
    (noiseLaw p).map (fun ω => partitionZeroBlock p d r L ω + V ω) A ≤
        rankOneRectangleHaar p d d A + rankOneRectangleHaar p L d (rankOneUnitFrame p d L)ᶜ ∧
      rankOneRectangleHaar p d d A ≤
        (noiseLaw p).map (fun ω => partitionZeroBlock p d r L ω + V ω) A +
          rankOneRectangleHaar p L d (rankOneUnitFrame p d L)ᶜ := by
  rw [noiseLaw_map_zeroBlock_add_tail p d r L V hV hmask]
  exact rankOneRectangleLaw_add_independent_event_bound p d d L ((noiseLaw p).map V) A hA

end PadicHua
