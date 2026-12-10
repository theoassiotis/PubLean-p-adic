module

public import LeanPadic.Infinite.PartitionOrbitalLimitBlocks

/-! Uniform measurable-event error transport through independent partition signals. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace PadicHua

/-- Uniform event inequalities survive an independent probability factor and a measurable map. -/
theorem partition_event_error_prod_map {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ ν : Measure α) [SFinite μ] [SFinite ν] (ρ : Measure β) [IsProbabilityMeasure ρ]
    (f : β × α → γ) (hf : Measurable f) (ε : ℝ≥0∞)
    (herr : ∀ A, MeasurableSet A → μ A ≤ ν A + ε ∧ ν A ≤ μ A + ε)
    (A : Set γ) (hA : MeasurableSet A) :
    ((ρ.prod μ).map f) A ≤ ((ρ.prod ν).map f) A + ε ∧
      ((ρ.prod ν).map f) A ≤ ((ρ.prod μ).map f) A + ε := by
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA,
    Measure.prod_apply (hA.preimage hf), Measure.prod_apply (hA.preimage hf)]
  have hpoint (b : β) := herr ((fun a => f (b, a)) ⁻¹' A)
    (hA.preimage (hf.comp (measurable_const.prodMk measurable_id)))
  constructor
  · calc
      _ ≤ ∫⁻ b, ν {a | (b, a) ∈ f ⁻¹' A} + ε ∂ρ :=
        lintegral_mono (fun b => (hpoint b).1)
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp; rfl
  · calc
      _ ≤ ∫⁻ b, μ {a | (b, a) ∈ f ⁻¹' A} + ε ∂ρ :=
        lintegral_mono (fun b => (hpoint b).2)
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp; rfl

variable (p : ℕ) [Fact p.Prime]

def partitionIntegralInclusion (d : ℕ) (U : Fin d → Fin d → ℤ_[p]) : FinMat p d :=
  fun i j => U i j

theorem measurable_partitionIntegralInclusion (d : ℕ) :
    Measurable (partitionIntegralInclusion p d) := by fun_prop [partitionIntegralInclusion]

def partitionSignalHaarLaw (lam : Partition) (d : ℕ) : Measure (FinMat p d) :=
  (((noiseLaw p).map (partitionSignalCorner p lam d)).prod (rankOneRectangleHaar p d d)).map
    (fun z => z.1 + partitionIntegralInclusion p d z.2)

theorem partitionSignal_indep_zeroBlock_add_tail (lam : Partition) (d L : ℕ)
    (V : Noise p → Fin d → Fin d → ℤ_[p]) (hV : Measurable V)
    (hmask : ∀ ω, V (partitionNoiseMask p (partitionLatentTail (partitionLength lam + L)) ω) = V ω) :
    IndepFun (partitionSignalCorner p lam d)
      (fun ω => partitionZeroBlock p d (partitionLength lam) L ω + V ω) (noiseLaw p) := by
  let r := partitionLength lam
  have hST : Disjoint (partitionLatentPrefix r) (partitionLatentTail r) := by
    apply Set.disjoint_left.mpr
    intro t hs ht
    exact (not_lt_of_ge ht.2) hs.2
  refine partitionNoise_indep_of_masks p (partitionLatentPrefix r) (partitionLatentTail r)
    hST (partitionSignalCorner p lam d)
    (fun ω => partitionZeroBlock p d r L ω + V ω)
    (measurable_partitionSignalCorner p lam d)
    ((measurable_partitionZeroBlock p d r L).add hV) (partitionSignalCorner_mask p lam d) ?_
  intro ω
  have hblock := partitionNoiseMask_support_mono p (partitionZeroBlock p d r L)
    (partitionLatentBlock r L) (partitionLatentTail r) (fun _ h => ⟨h.1, h.2.1⟩)
    (partitionZeroBlock_mask p d r L) ω
  have htail := partitionNoiseMask_support_mono p V
    (partitionLatentTail (r + L)) (partitionLatentTail r)
    (fun t h => ⟨h.1, by have := h.2; omega⟩) hmask ω
  rw [hblock, htail]

/-- Actual independent partition signal plus zero block and arbitrary later integral noise. -/
theorem partitionSignal_zeroBlock_tail_event_bound (lam : Partition) (d L : ℕ)
    (V : Noise p → Fin d → Fin d → ℤ_[p]) (hV : Measurable V)
    (hmask : ∀ ω, V (partitionNoiseMask p (partitionLatentTail (partitionLength lam + L)) ω) = V ω)
    (A : Set (FinMat p d)) (hA : MeasurableSet A) :
    ((noiseLaw p).map (fun ω => partitionSignalCorner p lam d ω +
      partitionIntegralInclusion p d (partitionZeroBlock p d (partitionLength lam) L ω + V ω))) A ≤
        partitionSignalHaarLaw p lam d A + rankOneRectangleHaar p L d (rankOneUnitFrame p d L)ᶜ ∧
      partitionSignalHaarLaw p lam d A ≤
        ((noiseLaw p).map (fun ω => partitionSignalCorner p lam d ω +
          partitionIntegralInclusion p d (partitionZeroBlock p d (partitionLength lam) L ω + V ω))) A +
            rankOneRectangleHaar p L d (rankOneUnitFrame p d L)ᶜ := by
  have : MeasurableAdd₂ (FinMat p d) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℚ_[p]))
  let V' : Noise p → Fin d → Fin d → ℤ_[p] := fun ω => partitionZeroBlock p d (partitionLength lam) L ω + V ω
  have hV' : Measurable V' := (measurable_partitionZeroBlock p d (partitionLength lam) L).add hV
  have hprod := IndepFun.map_prod_eq_prod_map_map
    (measurable_partitionSignalCorner p lam d).aemeasurable hV'.aemeasurable
    (partitionSignal_indep_zeroBlock_add_tail p lam d L V hV hmask)
  have hcombine : Measurable (fun z : FinMat p d × (Fin d → Fin d → ℤ_[p]) =>
      z.1 + partitionIntegralInclusion p d z.2) :=
    measurable_fst.add ((measurable_partitionIntegralInclusion p d).comp measurable_snd)
  have hmap : (noiseLaw p).map (fun ω => partitionSignalCorner p lam d ω +
      partitionIntegralInclusion p d (V' ω)) =
      (((noiseLaw p).map (partitionSignalCorner p lam d)).prod ((noiseLaw p).map V')).map
        (fun z => z.1 + partitionIntegralInclusion p d z.2) := by
    calc
      _ = ((noiseLaw p).map (fun ω => (partitionSignalCorner p lam d ω, V' ω))).map
          (fun z => z.1 + partitionIntegralInclusion p d z.2) := by
        rw [Measure.map_map hcombine ((measurable_partitionSignalCorner p lam d).prodMk hV')]
        rfl
      _ = _ := by rw [hprod]

  rw [hmap]
  exact partition_event_error_prod_map ((noiseLaw p).map V') (rankOneRectangleHaar p d d)
    ((noiseLaw p).map (partitionSignalCorner p lam d)) _
    hcombine _
    (partitionZeroBlock_add_tail_event_bound p d (partitionLength lam) L V hV hmask) A hA

/-- The mode-two residual rectangle in the source construction. -/
def partitionUniformNoise (d : ℕ) (ω : Noise p) : Fin d → Fin d → ℤ_[p] :=
  fun i j => ω (2, i.val, j.val)

theorem measurable_partitionUniformNoise (d : ℕ) : Measurable (partitionUniformNoise p d) := by
  fun_prop [partitionUniformNoise]

theorem noiseLaw_map_partitionUniformNoise (d : ℕ) :
    (noiseLaw p).map (partitionUniformNoise p d) = rankOneRectangleHaar p d d := by
  apply noiseLaw_map_finite_rankOne_array p d d (fun z => (2, z.1.val, z.2.val))
  intro a b h
  apply Prod.ext
  · have hh := congrArg (fun t : NoiseIndex => t.2.1) h
    exact Fin.ext hh
  · have hh := congrArg (fun t : NoiseIndex => t.2.2) h
    exact Fin.ext hh

theorem partitionSignal_indep_uniformNoise (lam : Partition) (d : ℕ) :
    IndepFun (partitionSignalCorner p lam d) (partitionUniformNoise p d) (noiseLaw p) := by
  let T : Set NoiseIndex := {t | t.1 = 2}
  have hST : Disjoint (partitionLatentPrefix (partitionLength lam)) T := by
    apply Set.disjoint_left.mpr
    intro t hs ht
    exact hs.1 ht
  apply partitionNoise_indep_of_masks p _ T hST _ _
    (measurable_partitionSignalCorner p lam d) (measurable_partitionUniformNoise p d)
    (partitionSignalCorner_mask p lam d)
  intro ω
  funext i j
  simp [partitionUniformNoise, partitionNoiseMask, T]

/-- The independent signal-plus-Haar target is exactly the prescribed source corner law. -/
theorem partitionSignalHaarLaw_eq_ergodicLaw_corner (lam : Partition) (d : ℕ) :
    partitionSignalHaarLaw p lam d =
      (ergodicLaw p (partitionParameter lam)).map (corner p d) := by
  have : MeasurableAdd₂ (FinMat p d) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℚ_[p]))
  have hcombine : Measurable (fun z : FinMat p d × (Fin d → Fin d → ℤ_[p]) =>
      z.1 + partitionIntegralInclusion p d z.2) :=
    measurable_fst.add ((measurable_partitionIntegralInclusion p d).comp measurable_snd)
  have hprod := IndepFun.map_prod_eq_prod_map_map
    (measurable_partitionSignalCorner p lam d).aemeasurable
    (measurable_partitionUniformNoise p d).aemeasurable
    (partitionSignal_indep_uniformNoise p lam d)
  rw [noiseLaw_map_partitionUniformNoise] at hprod
  rw [partitionSignalHaarLaw, ← hprod,
    Measure.map_map hcombine ((measurable_partitionSignalCorner p lam d).prodMk
      (measurable_partitionUniformNoise p d)), ergodicLaw,
    Measure.map_map (measurable_corner p d) (randomEntry_measurable p (partitionParameter lam))]
  apply Measure.map_congr
  apply Eventually.of_forall
  intro ω
  funext i j
  exact (randomEntry_partitionParameter_finite p lam ω i.val j.val).symm

end PadicHua
