module

public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-! A product-probability zero-one argument using finite cylinder approximation
and coordinate permutations which move finite supports disjointly. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal symmDiff
namespace PadicHua

/-- Independent copies approximating an event force that event to have probability zero or one. -/
theorem measure_zero_one_of_independent_approximations {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ C D : Set Ω,
      MeasurableSet C ∧ MeasurableSet D ∧ μ.real (A ∆ C) < ε ∧
        μ.real (A ∆ D) < ε ∧ μ.real C = μ.real D ∧ IndepSet C D μ) :
    μ A = 0 ∨ μ A = 1 := by
  have heq : μ.real A = μ.real A * μ.real A := by
    by_contra hne
    have hpos : 0 < |μ.real A - μ.real A * μ.real A| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    let ε := |μ.real A - μ.real A * μ.real A| / 8
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨C, D, hC, hD, hAC, hAD, hCD, hind⟩ := happrox ε hε
    have hnear := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ) hA.nullMeasurableSet hC.nullMeasurableSet
    have hnear' : |μ.real A - μ.real C| < ε := hnear.trans_lt hAC
    have hsub : (A ∩ A) ∆ (C ∩ D) ⊆ (A ∆ C) ∪ (A ∆ D) := by
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢
      tauto
    have hinter := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
      (hA.inter hA).nullMeasurableSet (hC.inter hD).nullMeasurableSet
    have hb := (measureReal_mono (μ := μ) hsub).trans
      (measureReal_union_le (μ := μ) (A ∆ C) (A ∆ D))
    have hindr : μ.real (C ∩ D) = μ.real C * μ.real C := by
      unfold Measure.real
      rw [hind.measure_inter_eq_mul, ENNReal.toReal_mul]
      change μ.real C * μ.real D = μ.real C * μ.real C
      rw [hCD]
    have hic : |μ.real A - μ.real C * μ.real C| < 2 * ε := by
      simp only [Set.inter_self, hindr] at hinter hb
      linarith
    have ha0 : 0 ≤ μ.real A := measureReal_nonneg
    have hc0 : 0 ≤ μ.real C := measureReal_nonneg
    have ha1 : μ.real A ≤ 1 := by simp
    have hc1 : μ.real C ≤ 1 := by simp
    have hsq : |μ.real C * μ.real C - μ.real A * μ.real A| ≤
        2 * |μ.real A - μ.real C| := by
      calc
        _ = |μ.real C - μ.real A| * |μ.real A + μ.real C| := by
          rw [← abs_mul]
          congr 1
          ring
        _ = |μ.real A - μ.real C| * |μ.real A + μ.real C| := by rw [abs_sub_comm]
        _ ≤ |μ.real A - μ.real C| * 2 := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_of_nonneg (by linarith : 0 ≤ μ.real A + μ.real C)]
          linarith
        _ = _ := by ring
    have ht := abs_sub_le (μ.real A) (μ.real C * μ.real C) (μ.real A * μ.real A)
    have hbound : |μ.real A - μ.real A * μ.real A| < 4 * ε := by linarith
    dsimp [ε] at hbound
    linarith
  apply measure_eq_zero_or_one_of_indepSet_self
  apply (indepSet_iff_measure_inter_eq_mul hA hA μ).mpr
  rw [Set.inter_self]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A)
    (ENNReal.mul_ne_top (measure_ne_top μ A) (measure_ne_top μ A))).mp
  simpa only [Measure.real, ENNReal.toReal_mul] using heq

/-- A measurable cylinder is independent of its copy on disjoint moved coordinates. -/
theorem product_cylinder_indep_moved {I E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (F : Finset I)
    (S : Set (F → E)) (hS : MeasurableSet S) (σ : I ≃ I)
    (hd : Disjoint (F : Set I) (σ '' (F : Set I))) :
    IndepSet (cylinder (α := fun _ : I => E) F S)
      ((fun ω : I → E => fun i => ω (σ i)) ⁻¹' cylinder (α := fun _ : I => E) F S)
      (Measure.infinitePi (fun _ : I => ν)) := by
  classical
  let μ := Measure.infinitePi (fun _ : I => ν)
  have hfin : Disjoint F (F.image σ) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hj
    exact Set.disjoint_left.mp hd hi ⟨j, hj, heq⟩
  have hind : iIndepFun (fun i (ω : I → E) => ω i) μ :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hr := hind.indepFun_finset F (F.image σ) hfin (fun _ => measurable_pi_apply _)
  let g : ((F.image σ) → E) → (F → E) := fun x i =>
    x ⟨σ i, Finset.mem_image.mpr ⟨i, i.property, rfl⟩⟩
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply _
  have hr' : IndepFun (Finset.restrict (π := fun _ : I => E) F)
      (fun ω : I → E => fun i : F => ω (σ i)) μ := by
    simpa only [Function.comp_def, id_eq, g, Finset.restrict_def] using hr.comp measurable_id hg
  have hC : MeasurableSet (cylinder (α := fun _ : I => E) F S) := by
    exact hS.preimage (by fun_prop : Measurable (Finset.restrict (π := fun _ : I => E) F))
  have hD : MeasurableSet ((fun ω : I → E => fun i => ω (σ i)) ⁻¹' cylinder (α := fun _ : I => E) F S) :=
    hC.preimage (by fun_prop)
  apply (indepSet_iff_measure_inter_eq_mul hC hD μ).mpr
  exact hr'.measure_inter_preimage_eq_mul S S hS hS

/-- Displacing every finite coordinate set while preserving an event forces probability zero or one. -/
theorem infinitePi_zero_one_of_displacing_permutations {I E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {A : Set (I → E)} (hA : MeasurableSet A)
    (hmoves : ∀ F : Finset I, ∃ σ : I ≃ I,
      Disjoint (F : Set I) (σ '' (F : Set I)) ∧
      MeasurePreserving (fun ω : I → E => fun i => ω (σ i))
        (Measure.infinitePi (fun _ : I => ν)) (Measure.infinitePi (fun _ : I => ν)) ∧
      (fun ω : I → E => fun i => ω (σ i)) ⁻¹' A = A) :
    (Measure.infinitePi (fun _ : I => ν)) A = 0 ∨
      (Measure.infinitePi (fun _ : I => ν)) A = 1 := by
  classical
  let μ := Measure.infinitePi (fun _ : I => ν)
  apply measure_zero_one_of_independent_approximations μ hA
  intro ε hε
  have hcover : ∃ D : Set (Set (I → E)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : I => E) ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    intro s hs
    simp only [Set.mem_singleton_iff] at hs
    subst s
    exact univ_mem_measurableCylinders _
  obtain ⟨C, hCyl, hclose⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ) isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hA
    (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨F, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hCyl
  obtain ⟨σ, hd, hmp, hinv⟩ := hmoves F
  let T : (I → E) → (I → E) := fun ω i => ω (σ i)
  let C := cylinder (α := fun _ : I => E) F S
  have hC : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hCyl
  have hD : MeasurableSet (T ⁻¹' C) := hC.preimage hmp.measurable
  have hreal : μ.real (A ∆ C) < ε := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top μ (C ∆ A)) ENNReal.ofReal_ne_top).mpr hclose
    simpa only [Measure.real, ENNReal.toReal_ofReal hε.le, symmDiff_comm, C] using hh
  refine ⟨C, T ⁻¹' C, hC, hD, hreal, ?_, ?_, ?_⟩
  · have heq : A ∆ (T ⁻¹' C) = T ⁻¹' (A ∆ C) := by
      rw [Set.preimage_symmDiff, hinv]
    rw [heq, hmp.measureReal_preimage (hA.symmDiff hC).nullMeasurableSet]
    exact hreal
  · exact (hmp.measureReal_preimage hC.nullMeasurableSet).symm
  · exact product_cylinder_indep_moved ν F S hS σ hd

end PadicHua
