module

public import LeanPadic.Infinite.CompactGL
public import LeanPadic.Infinite.PrimitiveFrames
public import LeanPadic.Infinite.RankOneLimitConvergence
public import Mathlib.Probability.ConditionalProbability

/-! Finite integral Haar row frames and conditioned independent additive Haar. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace PadicHua

/-- Rectangular determinant expansion, retaining all selections of rows. -/
private theorem det_rectangular_product {R : Type*} [CommRing R] {r N : ℕ}
    (A : Matrix (Fin r) (Fin N) R) (D : Matrix (Fin N) (Fin r) R) :
    (A * D).det = ∑ f : Fin r → Fin N, (∏ i, A i (f i)) * (D.submatrix f id).det := by
  let T := (Matrix.detRowAlternating : (Fin r → R) [⋀^Fin r]→ₗ[R] R).toMultilinearMap
  have hsum : A * D = fun i => ∑ t : Fin N, A i t • D t := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hsum]
  change T (fun i => ∑ t : Fin N, A i t • D t) = _
  rw [T.map_sum]
  apply Finset.sum_congr rfl
  intro f hf
  exact T.map_smul_univ (fun i => A i (f i)) (fun i => D (f i))

/-- Over a local ring, a right-invertible rectangular matrix has a unit column minor. -/
theorem exists_unit_column_minor_of_mul_eq_one {R : Type*} [CommRing R] [IsLocalRing R]
    {r N : ℕ} (A : Matrix (Fin r) (Fin N) R) (D : Matrix (Fin N) (Fin r) R)
    (hAD : A * D = 1) : ∃ f : Fin r → Fin N, IsUnit (A.submatrix id f) := by
  have ht : D.transpose * A.transpose = 1 := by
    rw [← Matrix.transpose_mul, hAD, Matrix.transpose_one]
  have hunit : IsUnit (∑ f : Fin r → Fin N,
      (∏ i, D.transpose i (f i)) * (A.transpose.submatrix f id).det) := by
    rw [← det_rectangular_product, ht, Matrix.det_one]
    exact isUnit_one
  obtain ⟨f, hf, hfu⟩ := IsLocalRing.exists_of_isUnit_sum hunit
  refine ⟨f, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  have hd := isUnit_of_mul_isUnit_right hfu
  simpa only [← Matrix.transpose_submatrix, Matrix.det_transpose] using hd

variable (p : ℕ) [Fact p.Prime]

def rowFrameMul {r N : ℕ} (A : Fin r → Fin N → ℤ_[p])
    (B : Matrix (Fin N) (Fin N) ℤ_[p]) : Fin r → Fin N → ℤ_[p] :=
  @HMul.hMul (Matrix (Fin r) (Fin N) ℤ_[p]) (Matrix (Fin N) (Fin N) ℤ_[p])
    (Matrix (Fin r) (Fin N) ℤ_[p]) inferInstance A B

def compactGLFirstRows {r N : ℕ} (hrN : r ≤ N) (B : IntegralGL p N) :
    (Fin r → Fin N → ℤ_[p]) := B.val.submatrix (Fin.castLE hrN) id

def primitiveRowFrames (r N : ℕ) : Set ((Fin r → Fin N → ℤ_[p])) :=
  {A | ∃ f : Fin r → Fin N, IsUnit (Matrix.submatrix A id f)}

theorem continuous_compactGLFirstRows {r N : ℕ} (hrN : r ≤ N) :
    Continuous (compactGLFirstRows p hrN) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun B : IntegralGL p N => B.val (Fin.castLE hrN i) j)
  exact (continuous_apply _).comp ((continuous_apply _).comp
    (integralGL_val_isClosedEmbedding p N).continuous)

theorem isOpen_primitiveRowFrames (r N : ℕ) : IsOpen (primitiveRowFrames p r N) := by
  unfold primitiveRowFrames
  simp only [Set.ofPred_exists]
  apply isOpen_iUnion
  intro f
  have heq : {A : (Fin r → Fin N → ℤ_[p]) | IsUnit (Matrix.submatrix A id f)} =
      {A | IsUnit (Matrix.submatrix A id f).det} := by
    ext A
    exact Matrix.isUnit_iff_isUnit_det _
  rw [heq]
  exact Units.isOpen.preimage (by fun_prop)

theorem compactGLFirstRows_mem_primitive {r N : ℕ} (hrN : r ≤ N) (B : IntegralGL p N) :
    compactGLFirstRows p hrN B ∈ primitiveRowFrames p r N := by
  apply exists_unit_column_minor_of_mul_eq_one _ (B⁻¹.val.submatrix id (Fin.castLE hrN))
  apply funext
  intro i
  apply funext
  intro j
  have h := congrFun (congrFun B.val_inv (Fin.castLE hrN i)) (Fin.castLE hrN j)
  simpa [compactGLFirstRows, Matrix.mul_apply, Matrix.one_apply,
    (Fin.castLE_injective hrN).eq_iff] using h

theorem primitiveRowFrames_iff_completion {r N : ℕ} (hrN : r ≤ N)
    (A : (Fin r → Fin N → ℤ_[p])) :
    A ∈ primitiveRowFrames p r N ↔ ∃ B : IntegralGL p N, compactGLFirstRows p hrN B = A := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨B, hB⟩ := exists_integralGL_completion p A f hf hrN
    exact ⟨B, funext (fun i => funext (fun j => hB i j))⟩
  · rintro ⟨B, rfl⟩
    exact compactGLFirstRows_mem_primitive p hrN B

theorem compactGLFirstRows_mul {r N : ℕ} (hrN : r ≤ N) (B C : IntegralGL p N) :
    compactGLFirstRows p hrN (B * C) = rowFrameMul p (compactGLFirstRows p hrN B) C.val := by
  ext i j
  rfl

theorem primitiveRowFrames_mul_preimage {r N : ℕ} (hrN : r ≤ N) (B : IntegralGL p N) :
    (fun A : (Fin r → Fin N → ℤ_[p]) => rowFrameMul p A B.val) ⁻¹' primitiveRowFrames p r N =
      primitiveRowFrames p r N := by
  ext A
  constructor
  · intro h
    obtain ⟨C, hC⟩ := (primitiveRowFrames_iff_completion p hrN _).mp h
    apply (primitiveRowFrames_iff_completion p hrN _).mpr
    refine ⟨C * B⁻¹, ?_⟩
    rw [compactGLFirstRows_mul, hC]
    simp [rowFrameMul, Matrix.mul_assoc]
  · intro h
    obtain ⟨C, rfl⟩ := (primitiveRowFrames_iff_completion p hrN _).mp h
    change rowFrameMul p (compactGLFirstRows p hrN C) B.val ∈ primitiveRowFrames p r N
    rw [← compactGLFirstRows_mul]
    exact compactGLFirstRows_mem_primitive p hrN _

def rowFrameMulAddEquiv {r N : ℕ} (B : IntegralGL p N) :
    (Fin r → Fin N → ℤ_[p]) ≃+ (Fin r → Fin N → ℤ_[p]) where
  toFun A := rowFrameMul p A B.val
  invFun A := rowFrameMul p A B⁻¹.val
  left_inv A := by simp [rowFrameMul, Matrix.mul_assoc]
  right_inv A := by simp [rowFrameMul, Matrix.mul_assoc]
  map_add' A C := by
    simpa only [rowFrameMul] using Matrix.add_mul
      (A : Matrix (Fin r) (Fin N) ℤ_[p]) C B.val

theorem rowFrameHaar_map_mul {r N : ℕ} (B : IntegralGL p N) :
    (rankOneRectangleHaar p r N).map (fun A : (Fin r → Fin N → ℤ_[p]) => rowFrameMul p A B.val) =
      rankOneRectangleHaar p r N := by
  have : LocallyCompactSpace ((Fin r → Fin N → ℤ_[p])) :=
    inferInstanceAs (LocallyCompactSpace (Fin r → Fin N → ℤ_[p]))
  have : SecondCountableTopology ((Fin r → Fin N → ℤ_[p])) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin N → ℤ_[p]))
  have : IsProbabilityMeasure (rankOneRectangleHaar p r N) :=
    rankOneRectangleHaar_isProbabilityMeasure p r N
  have : (rankOneRectangleHaar p r N).IsAddHaarMeasure :=
    rankOneRectangleHaar_isAddHaarMeasure p r N
  exact probability_addHaar_map_addEquiv
    (G := Fin r → Fin N → ℤ_[p]) (H := Fin r → Fin N → ℤ_[p])
    (rankOneRectangleHaar p r N) (rankOneRectangleHaar p r N) (rowFrameMulAddEquiv p B)
    (continuous_id.matrix_mul continuous_const) (continuous_id.matrix_mul continuous_const)

/-- Averaging identifies a stationary probability when almost all its orbit laws coincide. -/
theorem probability_eq_of_stationary_orbit_laws {X G : Type*}
    [MeasurableSpace X] [MeasurableSpace G]
    (ν : Measure X) (η : Measure G) (L : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (a : X × G → X) (ha : Measurable a)
    (hstationary : ∀ g, ν.map (fun x => a (x, g)) = ν)
    (horbit : ∀ᵐ x ∂ν, η.map (fun g => a (x, g)) = L) : ν = L := by
  ext A hA
  have hleft : ((ν.prod η).map a) A = ν A := by
    rw [Measure.map_apply ha hA, Measure.prod_apply_symm (hA.preimage ha)]
    have heq (g : G) : ν ((fun x => (x, g)) ⁻¹' (a ⁻¹' A)) = ν A := by
      have h := congrArg (fun μ : Measure X => μ A) (hstationary g)
      have hm : Measurable (fun x => a (x, g)) := ha.comp (measurable_id.prodMk measurable_const)
      rw [Measure.map_apply hm hA] at h
      exact h
    simp only [heq]
    simp
  have hright : ((ν.prod η).map a) A = L A := by
    rw [Measure.map_apply ha hA, Measure.prod_apply (hA.preimage ha)]
    calc
      _ = ∫⁻ _x : X, L A ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [horbit] with x hx
        have h := congrArg (fun μ : Measure X => μ A) hx
        have hm : Measurable (fun g => a (x, g)) := ha.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hm hA] at h
        exact h
      _ = _ := by simp
  exact hleft.symm.trans hright

theorem primitiveRowFrames_measure_pos {r N : ℕ} (hrN : r ≤ N) :
    0 < rankOneRectangleHaar p r N (primitiveRowFrames p r N) :=
  (isOpen_primitiveRowFrames p r N).measure_pos _
    ⟨compactGLFirstRows p hrN 1, compactGLFirstRows_mem_primitive p hrN 1⟩

def primitiveRowFrameLaw (r N : ℕ) : Measure ((Fin r → Fin N → ℤ_[p])) :=
  ProbabilityTheory.cond (rankOneRectangleHaar p r N) (primitiveRowFrames p r N)

theorem primitiveRowFrameLaw_isProbabilityMeasure {r N : ℕ} (hrN : r ≤ N) :
    IsProbabilityMeasure (primitiveRowFrameLaw p r N) :=
  ProbabilityTheory.cond_isProbabilityMeasure (primitiveRowFrames_measure_pos p hrN).ne'

theorem primitiveRowFrameLaw_map_mul {r N : ℕ} (hrN : r ≤ N) (B : IntegralGL p N) :
    (primitiveRowFrameLaw p r N).map (fun A : (Fin r → Fin N → ℤ_[p]) => rowFrameMul p A B.val) =
      primitiveRowFrameLaw p r N := by
  let F := fun A : (Fin r → Fin N → ℤ_[p]) => rowFrameMul p A B.val
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    change Measurable (fun A : Fin r → Fin N → ℤ_[p] => ∑ k, A i k * B.val k j)
    fun_prop
  have hP := (isOpen_primitiveRowFrames p r N).measurableSet
  ext A hA
  rw [Measure.map_apply hF hA]
  change ((rankOneRectangleHaar p r N) (primitiveRowFrames p r N))⁻¹ *
      ((rankOneRectangleHaar p r N).restrict (primitiveRowFrames p r N)) (F ⁻¹' A) = _
  rw [Measure.restrict_apply (hA.preimage hF)]
  change _ = ((rankOneRectangleHaar p r N) (primitiveRowFrames p r N))⁻¹ *
      ((rankOneRectangleHaar p r N).restrict (primitiveRowFrames p r N)) A
  rw [Measure.restrict_apply hA]
  congr 1
  have heq : F ⁻¹' A ∩ primitiveRowFrames p r N = F ⁻¹' (A ∩ primitiveRowFrames p r N) := by
    rw [Set.preimage_inter, primitiveRowFrames_mul_preimage p hrN B]
  rw [heq, ← Measure.map_apply hF (hA.inter hP), rowFrameHaar_map_mul]

/-- The first rows of actual multiplicative Haar GL have the conditioned product Haar law. -/
theorem compactGLHaar_map_firstRows {r N : ℕ} (hrN : r ≤ N) :
    (compactGLHaar p N).map (compactGLFirstRows p hrN) = primitiveRowFrameLaw p r N := by
  have : IsProbabilityMeasure (primitiveRowFrameLaw p r N) :=
    primitiveRowFrameLaw_isProbabilityMeasure p hrN
  have hval : Measurable (fun B : IntegralGL p N => (B.val : Fin N → Fin N → ℤ_[p])) :=
    (integralGL_val_measurableEmbedding p N).measurable
  have hact : Measurable (fun AB : (Fin r → Fin N → ℤ_[p]) × IntegralGL p N =>
      rowFrameMul p AB.1 AB.2.val) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    change Measurable (fun AB : (Fin r → Fin N → ℤ_[p]) × IntegralGL p N =>
      ∑ k, AB.1 i k * AB.2.val k j)
    apply Finset.measurable_sum
    intro k hk
    have hrow : Measurable (fun AB : (Fin r → Fin N → ℤ_[p]) × IntegralGL p N => AB.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hfirst : Measurable (fun AB : (Fin r → Fin N → ℤ_[p]) × IntegralGL p N => AB.1 i k) :=
      (measurable_pi_apply k).comp hrow
    have hsecond : Measurable (fun AB : (Fin r → Fin N → ℤ_[p]) × IntegralGL p N => AB.2.val k j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply k).comp (hval.comp measurable_snd))
    exact hfirst.mul hsecond
  symm
  apply probability_eq_of_stationary_orbit_laws (primitiveRowFrameLaw p r N)
    (compactGLHaar p N) _
    (fun AB : (Fin r → Fin N → ℤ_[p]) × IntegralGL p N => rowFrameMul p AB.1 AB.2.val)
    hact
  · exact primitiveRowFrameLaw_map_mul p hrN
  · have hmem : ∀ᵐ A ∂primitiveRowFrameLaw p r N, A ∈ primitiveRowFrames p r N :=
      ProbabilityTheory.ae_cond_mem (isOpen_primitiveRowFrames p r N).measurableSet
    filter_upwards [hmem] with A hA
    obtain ⟨C, rfl⟩ := (primitiveRowFrames_iff_completion p hrN A).mp hA
    rw [show (fun B : IntegralGL p N => rowFrameMul p (compactGLFirstRows p hrN C) B.val) =
      (compactGLFirstRows p hrN) ∘ (fun B => C * B) by
        funext B; exact (compactGLFirstRows_mul p hrN C B).symm]
    have hm : Measurable (fun B : IntegralGL p N => C * B) :=
      (continuous_const.mul continuous_id).measurable
    rw [← Measure.map_map (continuous_compactGLFirstRows p hrN).measurable hm,
      compactGLHaar_map_mul_left]

/-- Conditioning a probability on a positive event changes every event by at most
the discarded mass, in the two-sided additive formulation. -/
theorem probability_cond_event_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Set X) (hs : MeasurableSet s)
    (hpos : μ s ≠ 0) (A : Set X) :
    ProbabilityTheory.cond μ s A ≤ μ A + μ sᶜ ∧
      μ A ≤ ProbabilityTheory.cond μ s A + μ sᶜ := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ s) :=
    ProbabilityTheory.cond_isProbabilityMeasure hpos
  have hq : ProbabilityTheory.cond μ s A ≤ 1 := prob_le_one
  have hsum : μ s + μ sᶜ = 1 := by simpa using measure_add_measure_compl (μ := μ) hs
  have hmul := ProbabilityTheory.cond_mul_eq_inter hs A μ
  constructor
  · calc
      ProbabilityTheory.cond μ s A = ProbabilityTheory.cond μ s A * (μ s + μ sᶜ) := by rw [hsum, mul_one]
      _ = μ (s ∩ A) + ProbabilityTheory.cond μ s A * μ sᶜ := by rw [mul_add, hmul]
      _ ≤ μ A + μ sᶜ := add_le_add (measure_mono Set.inter_subset_right)
        (by simpa using mul_le_mul' hq (le_refl (μ sᶜ)))
  · have hsplit : μ A = μ (s ∩ A) + μ (sᶜ ∩ A) := by
      simpa [Set.inter_comm, Set.sdiff_eq] using (measure_inter_add_sdiff A hs).symm
    rw [hsplit, ← hmul]
    apply add_le_add
    · simpa using mul_le_mul' (le_refl (ProbabilityTheory.cond μ s A)) (show μ s ≤ 1 from prob_le_one)
    · exact measure_mono Set.inter_subset_left

theorem rowFrameHaar_map_transpose (r N : ℕ) :
    (rankOneRectangleHaar p r N).map (fun A i j => A j i) = rankOneRectangleHaar p N r := by
  let e : (Fin r → Fin N → ℤ_[p]) ≃+ (Fin N → Fin r → ℤ_[p]) :=
    { toFun := fun A i j => A j i
      invFun := fun A i j => A j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact probability_addHaar_map_addEquiv (rankOneRectangleHaar p r N)
    (rankOneRectangleHaar p N r) e (by dsimp [e]; fun_prop) (by dsimp [e]; fun_prop)

theorem rowFrameHaar_bad_primitive (r N : ℕ) :
    rankOneRectangleHaar p r N (primitiveRowFrames p r N)ᶜ =
      rankOneRectangleHaar p N r (rankOneUnitFrame p r N)ᶜ := by
  rw [← rowFrameHaar_map_transpose p r N,
    Measure.map_apply (by fun_prop) (measurableSet_rankOneUnitFrame p r N).compl]
  congr 1
  ext A
  change (¬ ∃ f : Fin r → Fin N, IsUnit (Matrix.submatrix A id f)) ↔
    ¬ ∃ f : Fin r → Fin N, IsUnit (Matrix.of (fun a b : Fin r => A b (f a)))
  apply not_congr
  apply exists_congr
  intro f
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  have heq : Matrix.of (fun a b : Fin r => A b (f a)) = (Matrix.submatrix A id f).transpose := rfl
  rw [heq, Matrix.det_transpose]

theorem tendsto_rowFrameHaar_bad_primitive (r : ℕ) :
    Tendsto (fun N : ℕ => rankOneRectangleHaar p r N (primitiveRowFrames p r N)ᶜ)
      atTop (𝓝 0) := by
  simpa only [rowFrameHaar_bad_primitive] using tendsto_rankOne_badFrame p r

theorem compactGLHaar_firstRows_event_error {r N : ℕ} (hrN : r ≤ N)
    (A : Set (Fin r → Fin N → ℤ_[p])) (_hA : MeasurableSet A) :
    ((compactGLHaar p N).map (compactGLFirstRows p hrN)) A ≤ rankOneRectangleHaar p r N A +
      rankOneRectangleHaar p r N (primitiveRowFrames p r N)ᶜ ∧
    rankOneRectangleHaar p r N A ≤ ((compactGLHaar p N).map (compactGLFirstRows p hrN)) A +
      rankOneRectangleHaar p r N (primitiveRowFrames p r N)ᶜ := by
  rw [compactGLHaar_map_firstRows]
  exact probability_cond_event_error _ _ (isOpen_primitiveRowFrames p r N).measurableSet
    (primitiveRowFrames_measure_pos p hrN).ne' A

/-- Fixed Haar GL rows approach independent additive Haar uniformly over every measurable
event, even though the ambient rectangle grows with N. -/
theorem compactGLHaar_firstRows_uniform_event_limit (r : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ hrN : r ≤ N, ∀ A : Set (Fin r → Fin N → ℤ_[p]), MeasurableSet A →
      ((compactGLHaar p N).map (compactGLFirstRows p hrN)) A ≤ rankOneRectangleHaar p r N A + ε ∧
      rankOneRectangleHaar p r N A ≤ ((compactGLHaar p N).map (compactGLFirstRows p hrN)) A + ε := by
  have hh := (tendsto_rowFrameHaar_bad_primitive p r).eventually (Iio_mem_nhds hε)
  filter_upwards [hh] with N hN hrN A hA
  obtain ⟨hu, hl⟩ := compactGLHaar_firstRows_event_error p hrN A hA
  exact ⟨hu.trans (add_le_add le_rfl hN.le), hl.trans (add_le_add le_rfl hN.le)⟩

end PadicHua
