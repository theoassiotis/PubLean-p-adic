module

public import LeanPadic.Infinite.Uniqueness
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! Conditional projective construction after Proposition 1.5 of
arXiv:2009.04762v2. Finite Hua probability and adjacent consistency remain
explicit hypotheses; this file does not assert either analytic input. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal

namespace PadicHua

variable (p : ℕ) [Fact p.Prime]

private theorem measurable_nextCorner (N : ℕ) : Measurable (nextCorner p N) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply _).comp (measurable_pi_apply _)

private theorem measurable_corner (N : ℕ) : Measurable (corner p N) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply _).comp (measurable_pi_apply _)

/-- Finite matrix coordinate spaces are standard Borel. -/
instance finMat_standardBorel (N : ℕ) : StandardBorelSpace (FinMat p N) := by
  exact inferInstanceAs (StandardBorelSpace (Fin N → Fin N → ℚ_[p]))

section SquareLaws

variable (ν : (n : ℕ) → Measure (FinMat p (n + 1)))
variable [∀ n : ℕ, IsProbabilityMeasure (ν n)]

/-- The actual conditional law of the next square given its previous corner. -/
def squareExtensionKernel (n : ℕ) : Kernel (FinMat p (n + 1)) (FinMat p (n + 2)) :=
  condDistrib id (nextCorner p (n + 1)) (ν (n + 1))

instance squareExtensionKernel_isMarkov (n : ℕ) : IsMarkovKernel (squareExtensionKernel p ν n) := by
  unfold squareExtensionKernel
  infer_instance

/-- Lift the conditional extension to the finite history of square matrices. -/
def squareHistoryKernel (n : ℕ) :
    Kernel ((i : Finset.Iic n) → FinMat p (i.val + 1)) (FinMat p (n + 2)) :=
  (squareExtensionKernel p ν n).comap
    (fun h => h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance squareHistoryKernel_isMarkov (n : ℕ) : IsMarkovKernel (squareHistoryKernel p ν n) := by
  unfold squareHistoryKernel
  infer_instance

/-- A genuine trajectory of conditional square extensions. -/
def squareTrajectoryMeasure : Measure ((n : ℕ) → FinMat p (n + 1)) :=
  Kernel.trajMeasure (ν 0) (squareHistoryKernel p ν)

instance squareTrajectoryMeasure_isProbabilityMeasure :
    IsProbabilityMeasure (squareTrajectoryMeasure p ν) := by
  unfold squareTrajectoryMeasure
  infer_instance

private theorem squareTrajectory_initial :
    (squareTrajectoryMeasure p ν).map (fun w => w 0) = ν 0 := by
  have hmap : (squareTrajectoryMeasure p ν).map
      (Preorder.frestrictLe (π := fun n : ℕ => FinMat p (n + 1)) 0) =
      (ν 0).map (MeasurableEquiv.piUnique _).symm := by
    unfold squareTrajectoryMeasure Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have heval : (fun w : (n : ℕ) → FinMat p (n + 1) => w 0) =
      (fun h : (i : Finset.Iic 0) → FinMat p (i.val + 1) =>
        h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
      Preorder.frestrictLe (π := fun n : ℕ => FinMat p (n + 1)) 0 := rfl
  rw [heval, ← Measure.map_map (by fun_prop) (by fun_prop), hmap,
    Measure.map_map (by fun_prop) (by fun_prop)]
  convert (Measure.map_id : (ν 0).map id = ν 0) using 1
  congr 1

private theorem map_last_compProd {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (κ : Kernel β γ) [IsSFiniteKernel κ]
    (f : α → β) (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (fun z : α × γ => (f z.1, z.2)) = μ.map f ⊗ₘ κ := by
  ext B hB
  rw [Measure.map_apply (by fun_prop) hB,
    Measure.compProd_apply (hB.preimage (by fun_prop)), Measure.compProd_apply hB,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hB) hf]
  rfl

private theorem squareTrajectory_pair (n : ℕ) :
    (squareTrajectoryMeasure p ν).map (fun w => (w n, w (n + 1))) =
      ((squareTrajectoryMeasure p ν).map (fun w => w n)) ⊗ₘ squareExtensionKernel p ν n := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun n : ℕ => FinMat p (n + 1)) (μ₀ := ν 0) (κ := squareHistoryKernel p ν) (a := n)
  let f : ((i : Finset.Iic n) → FinMat p (i.val + 1)) → FinMat p (n + 1) :=
    fun h => h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hf : Measurable f := measurable_pi_apply _
  have hm := congrArg (fun μ => μ.map (fun z => (f z.1, z.2))) h
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hm
  have hleft : ((squareTrajectoryMeasure p ν).map
      (Preorder.frestrictLe (π := fun n : ℕ => FinMat p (n + 1)) n) ⊗ₘ
        squareHistoryKernel p ν n).map (fun z => (f z.1, z.2)) =
      ((squareTrajectoryMeasure p ν).map (fun w => w n)) ⊗ₘ squareExtensionKernel p ν n := by
    change (_ ⊗ₘ (squareExtensionKernel p ν n).comap f hf).map _ = _
    rw [map_last_compProd, Measure.map_map hf (by fun_prop)]
    rfl
  exact (hleft.symm.trans hm).symm

/-- Consistent finite square laws are the actual trajectory marginals. -/
theorem squareTrajectory_marginal
    (hν : ∀ n : ℕ, (ν (n + 1)).map (nextCorner p (n + 1)) = ν n) (n : ℕ) :
    (squareTrajectoryMeasure p ν).map (fun w => w n) = ν n := by
  induction n with
  | zero => exact squareTrajectory_initial p ν
  | succ n ih =>
    have hpair := squareTrajectory_pair p ν n
    rw [ih, ← hν n] at hpair
    have hdis := compProd_map_condDistrib
      (μ := ν (n + 1)) ((measurable_nextCorner p (n + 1)).aemeasurable)
      (measurable_id.aemeasurable)
    change _ ⊗ₘ squareExtensionKernel p ν n = _ at hdis
    rw [hdis] at hpair
    have hm := congrArg (fun μ => μ.map Prod.snd) hpair
    rw [Measure.map_map measurable_snd (by fun_prop),
      Measure.map_map measurable_snd ((measurable_nextCorner p (n + 1)).prodMk measurable_id)] at hm
    simpa only [Function.comp_def, Measure.map_id] using hm

/-- Adjacent squares have the specified finite coupling, not merely the right marginals. -/
theorem squareTrajectory_pair_law
    (hν : ∀ n : ℕ, (ν (n + 1)).map (nextCorner p (n + 1)) = ν n) (n : ℕ) :
    (squareTrajectoryMeasure p ν).map (fun w => (w n, w (n + 1))) =
      (ν (n + 1)).map (fun Z => (nextCorner p (n + 1) Z, Z)) := by
  rw [squareTrajectory_pair, squareTrajectory_marginal p ν hν n, ← hν n]
  exact compProd_map_condDistrib ((measurable_nextCorner p (n + 1)).aemeasurable)
    measurable_id.aemeasurable

/-- The conditional-square trajectory is almost surely coherent. -/
theorem squareTrajectory_coherent
    (hν : ∀ n : ℕ, (ν (n + 1)).map (nextCorner p (n + 1)) = ν n) :
    ∀ᵐ w ∂squareTrajectoryMeasure p ν, ∀ n : ℕ,
      nextCorner p (n + 1) (w (n + 1)) = w n := by
  apply ae_all_iff.mpr
  intro n
  have hgraph : MeasurableSet {z : FinMat p (n + 1) × FinMat p (n + 2) |
      nextCorner p (n + 1) z.2 = z.1} :=
    measurableSet_eq_fun ((measurable_nextCorner p (n + 1)).comp measurable_snd) measurable_fst
  apply (ae_map_iff (μ := squareTrajectoryMeasure p ν)
    (f := fun w : (n : ℕ) → FinMat p (n + 1) => (w n, w (n + 1)))
    ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))).aemeasurable hgraph).mp
  rw [squareTrajectory_pair_law p ν hν n]
  apply (ae_map_iff (((measurable_nextCorner p (n + 1)).prodMk measurable_id).aemeasurable) hgraph).mpr
  exact Filter.Eventually.of_forall (fun _ => rfl)

end SquareLaws

/-- Recover every matrix entry from the first square large enough to contain it. -/
def reconstructSquares (w : (n : ℕ) → FinMat p (n + 1)) : InfMat p := fun i j =>
  w (max i j) ⟨i, Nat.lt_succ_of_le (Nat.le_max_left i j)⟩
    ⟨j, Nat.lt_succ_of_le (Nat.le_max_right i j)⟩

/-- Reconstruction is a measurable map of genuine countable product spaces. -/
theorem reconstructSquares_measurable : Measurable (reconstructSquares p) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply _).comp
    ((measurable_pi_apply _).comp (measurable_pi_apply _))

private theorem coherent_square_entry (w : (n : ℕ) → FinMat p (n + 1))
    (hw : ∀ n : ℕ, nextCorner p (n + 1) (w (n + 1)) = w n)
    (n m : ℕ) (hnm : n ≤ m) (i j : Fin (n + 1)) :
    w m ⟨i.val, i.isLt.trans_le (Nat.succ_le_succ hnm)⟩
      ⟨j.val, j.isLt.trans_le (Nat.succ_le_succ hnm)⟩ = w n i j := by
  refine Nat.le_induction (by rfl) ?_ m hnm
  intro m hnm ih
  have hm := congrFun (congrFun (hw m)
    ⟨i.val, i.isLt.trans_le (Nat.succ_le_succ hnm)⟩)
      ⟨j.val, j.isLt.trans_le (Nat.succ_le_succ hnm)⟩
  exact hm.trans ih

/-- On coherent trajectories reconstruction has precisely the recorded square corners. -/
theorem reconstructSquares_corner (w : (n : ℕ) → FinMat p (n + 1))
    (hw : ∀ n : ℕ, nextCorner p (n + 1) (w (n + 1)) = w n) (n : ℕ) :
    corner p (n + 1) (reconstructSquares p w) = w n := by
  funext i j
  have hmax : max i.val j.val ≤ n := max_le (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  exact (coherent_square_entry p w hw (max i.val j.val) n hmax
    ⟨i.val, Nat.lt_succ_of_le (Nat.le_max_left _ _)⟩
    ⟨j.val, Nat.lt_succ_of_le (Nat.le_max_right _ _)⟩).symm

/-- Construct an infinite matrix law from any normalized coherent square-law family. -/
theorem exists_square_law_limit
    (ν : (n : ℕ) → Measure (FinMat p (n + 1)))
    [∀ n : ℕ, IsProbabilityMeasure (ν n)]
    (hν : ∀ n : ℕ, (ν (n + 1)).map (nextCorner p (n + 1)) = ν n) :
    ∃ μ : Measure (InfMat p), IsProbabilityMeasure μ ∧
      ∀ n : ℕ, μ.map (corner p (n + 1)) = ν n := by
  let μ := (squareTrajectoryMeasure p ν).map (reconstructSquares p)
  refine ⟨μ, ?_, fun n => ?_⟩
  · constructor
    rw [Measure.map_apply (reconstructSquares_measurable p) MeasurableSet.univ]
    simp only [Set.preimage_univ, measure_univ]
  · change ((squareTrajectoryMeasure p ν).map (reconstructSquares p)).map (corner p (n + 1)) = ν n
    rw [Measure.map_map (measurable_corner p (n + 1)) (reconstructSquares_measurable p)]
    calc
      _ = (squareTrajectoryMeasure p ν).map (fun w => w n) := by
        apply Measure.map_congr
        filter_upwards [squareTrajectory_coherent p ν hν] with w hw
        exact reconstructSquares_corner p w hw n
      _ = ν n := squareTrajectory_marginal p ν hν n

/-- Conditional existence and uniqueness after Proposition 1.5. The named
finite probability and consistency hypotheses are discharged downstream in `HuaMeasure`. -/
theorem infiniteHua_existsUnique_of_finite_probability_consistency (s : ℝ)
    (finite_probability : ∀ N : ℕ, 1 ≤ N → IsProbabilityMeasure (finiteHua p s N))
    (finite_consistency : ∀ N : ℕ, 1 ≤ N →
      (finiteHua p s (N + 1)).map (nextCorner p N) = finiteHua p s N) :
    ∃! μ : Measure (InfMat p), IsInfiniteHua p s μ := by
  let ν : (n : ℕ) → Measure (FinMat p (n + 1)) := fun n => finiteHua p s (n + 1)
  let (n : ℕ) : IsProbabilityMeasure (ν n) := finite_probability (n + 1) (by omega)
  have hν : ∀ n : ℕ, (ν (n + 1)).map (nextCorner p (n + 1)) = ν n :=
    fun n => finite_consistency (n + 1) (by omega)
  obtain ⟨μ, hprob, hcorner⟩ := exists_square_law_limit p ν hν
  have hμ : IsInfiniteHua p s μ := by
    refine ⟨hprob, fun N hN => ?_⟩
    cases N with
    | zero => omega
    | succ n => exact hcorner n
  exact ⟨μ, hμ, fun ρ hρ => infiniteHua_unique p s ρ μ hρ hμ⟩

end PadicHua
