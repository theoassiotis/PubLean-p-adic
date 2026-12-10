module

public import LeanPadic.Haar.HuaDensity
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Coordinates for integrating the final row and column of a finite matrix.
The final row includes the bottom-right entry; the final column excludes it. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

abbrev CornerFiber (N : ℕ) := (Fin (N + 1) → ℚ_[p]) × (Fin N → ℚ_[p])

def cornerFiberHaar (N : ℕ) : Measure (CornerFiber p N) :=
  (Measure.pi (fun _ : Fin (N + 1) => scalarHaar p)).prod
    (Measure.pi (fun _ : Fin N => scalarHaar p))

def appendCorner {N : ℕ} (A : FinMat p N) (v : CornerFiber p N) : FinMat p (N + 1) :=
  fun i => Fin.lastCases v.1 (fun i j => Fin.lastCases (v.2 i) (A i) j) i

@[simp] theorem appendCorner_castSucc_castSucc {N : ℕ} (A : FinMat p N)
    (v : CornerFiber p N) (i j : Fin N) :
    appendCorner p A v i.castSucc j.castSucc = A i j := by simp [appendCorner]

@[simp] theorem appendCorner_last {N : ℕ} (A : FinMat p N)
    (v : CornerFiber p N) (j : Fin (N + 1)) :
    appendCorner p A v (Fin.last N) j = v.1 j := by simp [appendCorner]

@[simp] theorem appendCorner_castSucc_last {N : ℕ} (A : FinMat p N)
    (v : CornerFiber p N) (i : Fin N) :
    appendCorner p A v i.castSucc (Fin.last N) = v.2 i := by simp [appendCorner]

@[simp] theorem nextCorner_appendCorner {N : ℕ} (A : FinMat p N)
    (v : CornerFiber p N) : nextCorner p N (appendCorner p A v) = A := by
  ext i j
  simp [nextCorner]

def cornerBlockEquiv (N : ℕ) : FinMat p (N + 1) ≃+
    FinMat p N × CornerFiber p N where
  toFun Z := (nextCorner p N Z, (Z (Fin.last N), fun i => Z i.castSucc (Fin.last N)))
  invFun z := appendCorner p z.1 z.2
  left_inv Z := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [nextCorner]
  right_inv z := by
    rcases z with ⟨A, r, c⟩
    simp only [nextCorner_appendCorner]
    congr 2 <;> funext i <;> simp
  map_add' Z W := rfl

@[simp] theorem cornerBlockEquiv_fst (N : ℕ) (Z : FinMat p (N + 1)) :
    (cornerBlockEquiv p N Z).1 = nextCorner p N Z := rfl

theorem continuous_cornerBlockEquiv (N : ℕ) : Continuous (cornerBlockEquiv p N) := by
  apply Continuous.prodMk
  · exact continuous_pi (fun i => continuous_pi (fun j =>
      (continuous_apply _).comp (continuous_apply _)))
  · exact (continuous_apply _).prodMk
      (continuous_pi (fun i => (continuous_apply _).comp (continuous_apply _)))

theorem continuous_appendCorner (N : ℕ) :
    Continuous (fun z : FinMat p N × CornerFiber p N => appendCorner p z.1 z.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [appendCorner_last]
    fun_prop
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [appendCorner_castSucc_last]
      fun_prop
    · simp only [appendCorner_castSucc_castSucc]
      fun_prop

def cornerBlockMeasurableEquiv (N : ℕ) : FinMat p (N + 1) ≃ᵐ
    FinMat p N × CornerFiber p N where
  toEquiv := (cornerBlockEquiv p N).toEquiv
  measurable_toFun := (continuous_cornerBlockEquiv p N).measurable
  measurable_invFun := (continuous_appendCorner p N).measurable

/-- Every minor of the previous corner is among the minors of the larger matrix. -/
theorem gamma_nextCorner_le {N : ℕ} (Z : FinMat p (N + 1)) :
    gamma p N (nextCorner p N Z) ≤ gamma p (N + 1) Z := by
  apply (gamma_le_iff p _ _).mpr
  intro r f g
  exact minor_nnnorm_le_gamma p Z ⟨r.val, by omega⟩
    (fun i => (f i).castSucc) (fun j => (g j).castSucc)

instance cornerFiberHaar_sigmaFinite (N : ℕ) : SigmaFinite (cornerFiberHaar p N) := by
  unfold cornerFiberHaar
  infer_instance

/-- Splitting off the last row and column preserves the normalized additive
Haar measures. This is a coordinate theorem, with no Hua consistency input. -/
theorem measurePreserving_cornerBlockEquiv (N : ℕ) :
    MeasurePreserving (cornerBlockEquiv p N) (matrixHaar p (N + 1))
      ((matrixHaar p N).prod (cornerFiberHaar p N)) := by
  have : LocallyCompactSpace (FinMat p N × CornerFiber p N) :=
    inferInstanceAs (LocallyCompactSpace ((Fin N → Fin N → ℚ_[p]) ×
      (Fin (N + 1) → ℚ_[p]) × (Fin N → ℚ_[p])))
  have : SecondCountableTopology (FinMat p N × CornerFiber p N) :=
    inferInstanceAs (SecondCountableTopology ((Fin N → Fin N → ℚ_[p]) ×
      (Fin (N + 1) → ℚ_[p]) × (Fin N → ℚ_[p])))
  have : Measure.IsAddHaarMeasure (scalarHaar p) := by
    unfold scalarHaar
    infer_instance
  let e := cornerBlockEquiv p N
  let μ := (matrixHaar p N).prod (cornerFiberHaar p N)
  have hμ : Measure.IsAddHaarMeasure μ := by
    have hr : Measure.IsAddHaarMeasure
        (Measure.pi (fun _ : Fin (N + 1) => scalarHaar p)) := by infer_instance
    have hc : Measure.IsAddHaarMeasure
        (Measure.pi (fun _ : Fin N => scalarHaar p)) := by infer_instance
    have hf : Measure.IsAddHaarMeasure (cornerFiberHaar p N) := by
      exact inferInstanceAs (Measure.IsAddHaarMeasure
        ((Measure.pi (fun _ : Fin (N + 1) => scalarHaar p)).prod
          (Measure.pi (fun _ : Fin N => scalarHaar p))))
    exact inferInstanceAs (Measure.IsAddHaarMeasure
      ((matrixHaar p N).prod (cornerFiberHaar p N)))
  have hm : Continuous e := continuous_cornerBlockEquiv p N
  have hm' : Continuous e.symm := continuous_appendCorner p N
  have : Measure.IsAddHaarMeasure ((matrixHaar p (N + 1)).map e) :=
    e.isAddHaarMeasure_map (matrixHaar p (N + 1)) hm hm'
  let A : Set (FinMat p N) := {Z | ∀ i j, ‖Z i j‖ ≤ 1}
  let R : Set (Fin (N + 1) → ℚ_[p]) := {v | ∀ j, ‖v j‖ ≤ 1}
  let C : Set (Fin N → ℚ_[p]) := {v | ∀ i, ‖v i‖ ≤ 1}
  let S := A ×ˢ (R ×ˢ C)
  have hS : MeasurableSet S := by dsimp [S, A, R, C]; measurability
  have hrow : (Measure.pi (fun _ : Fin (N + 1) => scalarHaar p)) R = 1 := by
    have hR : R = Set.univ.pi (fun _ : Fin (N + 1) => {x : ℚ_[p] | ‖x‖ ≤ 1}) := by
      ext v; simp [R]
    rw [hR, Measure.pi_pi]
    simp
  have hcol : (Measure.pi (fun _ : Fin N => scalarHaar p)) C = 1 := by
    have hC : C = Set.univ.pi (fun _ : Fin N => {x : ℚ_[p] | ‖x‖ ≤ 1}) := by
      ext v; simp [C]
    rw [hC, Measure.pi_pi]
    simp
  have hmass : μ S = 1 := by
    dsimp [μ, S, cornerFiberHaar]
    rw [Measure.prod_prod, Measure.prod_prod, hrow, hcol,
      additiveHaarNormalization]
    simp
  have hpre : e ⁻¹' S = {Z : FinMat p (N + 1) | ∀ i j, ‖Z i j‖ ≤ 1} := by
    ext Z
    change ((∀ i j : Fin N, ‖Z i.castSucc j.castSucc‖ ≤ 1) ∧
      (∀ j, ‖Z (Fin.last N) j‖ ≤ 1) ∧
      (∀ i : Fin N, ‖Z i.castSucc (Fin.last N)‖ ≤ 1)) ↔ _
    constructor
    · rintro ⟨hA, hR, hC⟩ i j
      refine Fin.lastCases (hR j) (fun i => ?_) i
      exact Fin.lastCases (hC i) (fun j => hA i j) j
    · intro h
      exact ⟨fun i j => h _ _, fun j => h _ _, fun i => h _ _⟩
  have hmapped : (matrixHaar p (N + 1)).map e S = 1 := by
    rw [Measure.map_apply hm.measurable hS, hpre, additiveHaarNormalization]
  have hsmul := Measure.isAddLeftInvariant_eq_smul ((matrixHaar p (N + 1)).map e) μ
  have hc := congrArg (fun ν : Measure (FinMat p N × CornerFiber p N) => ν S) hsmul
  simp only [hmapped, Measure.smul_apply, hmass, ENNReal.smul_def, smul_eq_mul,
    mul_one] at hc
  have hc' : Measure.addHaarScalarFactor ((matrixHaar p (N + 1)).map e) μ = 1 :=
    ENNReal.coe_inj.mp hc.symm
  rw [hc', one_smul] at hsmul
  exact ⟨hm.measurable, hsmul⟩

end PadicHua
