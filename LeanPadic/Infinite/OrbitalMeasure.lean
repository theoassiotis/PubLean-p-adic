module

public import LeanPadic.Infinite.OrbitalMeasureAction
public import LeanPadic.FiniteHua.Probability
public import LeanPadic.Haar.FiniteHuaInvariance
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Basic

/-! Actual finite orbital probabilities and disintegration of invariant finite
matrix probabilities over their singular spectra. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Two independent actual compact GL Haar bases. -/
def finiteOrbitHaar (N : ℕ) : Measure (IntegralGL p N × IntegralGL p N) :=
  (compactGLHaar p N).prod (compactGLHaar p N)

instance finiteOrbitHaar_isProbabilityMeasure (N : ℕ) :
    IsProbabilityMeasure (finiteOrbitHaar p N) := by
  unfold finiteOrbitHaar
  infer_instance

theorem continuous_finiteAction_bases {N : ℕ} (Z : FinMat p N) :
    Continuous (fun BC : IntegralGL p N × IntegralGL p N => finiteAction p BC.1 BC.2 Z) := by
  unfold finiteAction
  exact (((continuous_rationalMatrix p N).comp continuous_fst).mul continuous_const).mul
    ((continuous_rationalMatrix p N).comp continuous_snd.inv)

/-- Averaging a finite matrix over two independent integral bases. -/
def finiteOrbitAverage {N : ℕ} (Z : FinMat p N) : Measure (FinMat p N) :=
  (finiteOrbitHaar p N).map (fun BC => finiteAction p BC.1 BC.2 Z)

instance finiteOrbitAverage_isProbabilityMeasure {N : ℕ} (Z : FinMat p N) :
    IsProbabilityMeasure (finiteOrbitAverage p Z) := by
  unfold finiteOrbitAverage
  infer_instance

/-- The literal orbital measure of the prescribed finite singular spectrum. -/
def finiteOrbitalMeasure {N : ℕ} (k : DeltaN N) : Measure (FinMat p N) :=
  finiteOrbitAverage p (Matrix.diagonal (fun j => diagEntry p (k.val j)))

instance finiteOrbitalMeasure_isProbabilityMeasure {N : ℕ} (k : DeltaN N) :
    IsProbabilityMeasure (finiteOrbitalMeasure p k) := by
  unfold finiteOrbitalMeasure
  infer_instance

theorem finiteOrbitHaar_measurePreserving_mul_left {N : ℕ} (B C : IntegralGL p N) :
    MeasurePreserving (Prod.map (fun D => B * D) (fun E => C * E))
      (finiteOrbitHaar p N) (finiteOrbitHaar p N) :=
  (compactGLHaar_measurePreserving_mul_left p B).prod
    (compactGLHaar_measurePreserving_mul_left p C)

theorem finiteOrbitHaar_measurePreserving_mul_right {N : ℕ} (B C : IntegralGL p N) :
    MeasurePreserving (Prod.map (fun D => D * B) (fun E => E * C))
      (finiteOrbitHaar p N) (finiteOrbitHaar p N) :=
  (compactGLHaar_measurePreserving_mul_right p B).prod
    (compactGLHaar_measurePreserving_mul_right p C)

/-- Every actual orbital average is invariant under the full finite two-sided action. -/
theorem finiteOrbitAverage_map_finiteAction {N : ℕ} (B C : IntegralGL p N) (Z : FinMat p N) :
    (finiteOrbitAverage p Z).map (finiteAction p B C) = finiteOrbitAverage p Z := by
  unfold finiteOrbitAverage
  rw [Measure.map_map (continuous_finiteAction p B C).measurable
    (continuous_finiteAction_bases p Z).measurable]
  have heq : (finiteAction p B C) ∘ (fun DE : IntegralGL p N × IntegralGL p N =>
      finiteAction p DE.1 DE.2 Z) =
      (fun DE : IntegralGL p N × IntegralGL p N => finiteAction p DE.1 DE.2 Z) ∘
        Prod.map (fun D => B * D) (fun E => C * E) := by
    funext DE
    exact finiteAction_comp p B C DE.1 DE.2 Z
  rw [heq, ← Measure.map_map (continuous_finiteAction_bases p Z).measurable
    (finiteOrbitHaar_measurePreserving_mul_left p B C).measurable,
    (finiteOrbitHaar_measurePreserving_mul_left p B C).map_eq]

/-- Changing the starting matrix within its finite orbit leaves the average unchanged. -/
theorem finiteOrbitAverage_finiteAction {N : ℕ} (B C : IntegralGL p N) (Z : FinMat p N) :
    finiteOrbitAverage p (finiteAction p B C Z) = finiteOrbitAverage p Z := by
  unfold finiteOrbitAverage
  have heq : (fun DE : IntegralGL p N × IntegralGL p N =>
      finiteAction p DE.1 DE.2 (finiteAction p B C Z)) =
      (fun DE : IntegralGL p N × IntegralGL p N => finiteAction p DE.1 DE.2 Z) ∘
        Prod.map (fun D => D * B) (fun E => E * C) := by
    funext DE
    exact finiteAction_comp p DE.1 DE.2 B C Z
  rw [heq, ← Measure.map_map (continuous_finiteAction_bases p Z).measurable
    (finiteOrbitHaar_measurePreserving_mul_right p B C).measurable,
    (finiteOrbitHaar_measurePreserving_mul_right p B C).map_eq]

/-- Every matrix with the prescribed singular witness has its exact orbital law. -/
theorem finiteOrbitAverage_eq_orbital_of_singularWitness {N : ℕ} (Z : FinMat p N)
    (k : DeltaN N) (hk : singularWitness p Z k) :
    finiteOrbitAverage p Z = finiteOrbitalMeasure p k := by
  obtain ⟨B, C, rfl⟩ := hk
  have hZ : rationalMatrix p B * Matrix.diagonal (fun j => diagEntry p (k.val j)) *
      rationalMatrix p C = finiteAction p B C⁻¹
        (Matrix.diagonal (fun j => diagEntry p (k.val j))) := by
    simp only [finiteAction, inv_inv]
  rw [hZ, finiteOrbitAverage_finiteAction]
  rfl

/-- The actual singular numbers identify the orbital average of every matrix. -/
theorem finiteOrbitAverage_eq_orbital {N : ℕ} (Z : FinMat p N) :
    finiteOrbitAverage p Z = finiteOrbitalMeasure p (singularNumbers p N Z) :=
  finiteOrbitAverage_eq_orbital_of_singularWitness p Z _ (singularNumbers_spec p N Z)

/-- The finite orbital family is a genuine measurable measure-valued map. -/
theorem measurable_finiteOrbitalMeasure (N : ℕ) :
    Measurable (finiteOrbitalMeasure p (N := N)) := measurable_of_countable _

/-- The actual finite orbital family bundled as a probability kernel. -/
def finiteOrbitalKernel (N : ℕ) : ProbabilityTheory.Kernel (DeltaN N) (FinMat p N) where
  toFun := finiteOrbitalMeasure p
  measurable' := measurable_finiteOrbitalMeasure p N

@[simp] theorem finiteOrbitalKernel_apply (N : ℕ) (k : DeltaN N) :
    finiteOrbitalKernel p N k = finiteOrbitalMeasure p k := rfl

instance finiteOrbitalKernel_isMarkov (N : ℕ) :
    ProbabilityTheory.IsMarkovKernel (finiteOrbitalKernel p N) := by
  constructor
  intro k
  exact finiteOrbitalMeasure_isProbabilityMeasure p k

theorem measurable_finiteOrbitAverage (N : ℕ) :
    Measurable (finiteOrbitAverage p (N := N)) := by
  have heq : finiteOrbitAverage p (N := N) = finiteOrbitalMeasure p ∘ singularNumbers p N :=
    funext (finiteOrbitAverage_eq_orbital p)
  rw [heq]
  exact (measurable_finiteOrbitalMeasure p N).comp (measurable_singularNumbers p N)

/-- The orbital probability is concentrated on exactly its actual singular spectrum. -/
theorem finiteOrbitalMeasure_map_singularNumbers {N : ℕ} (k : DeltaN N) :
    (finiteOrbitalMeasure p k).map (singularNumbers p N) = Measure.dirac k := by
  unfold finiteOrbitalMeasure finiteOrbitAverage
  rw [Measure.map_map (measurable_singularNumbers p N)
    (continuous_finiteAction_bases p _).measurable]
  have heq : singularNumbers p N ∘
      (fun BC : IntegralGL p N × IntegralGL p N =>
        finiteAction p BC.1 BC.2 (Matrix.diagonal (fun j => diagEntry p (k.val j)))) =
      fun _ => k := by
    funext BC
    exact singularNumbers_finiteAction_diagonal p k BC.1 BC.2
  rw [heq]
  simp

theorem finiteOrbitalMeasure_map_finiteAction {N : ℕ} (B C : IntegralGL p N) (k : DeltaN N) :
    (finiteOrbitalMeasure p k).map (finiteAction p B C) = finiteOrbitalMeasure p k :=
  finiteOrbitAverage_map_finiteAction p B C _

/-- The all-bottom spectrum has the actual zero-matrix point mass as its orbit. -/
@[simp] theorem finiteOrbitalMeasure_bottom (N : ℕ) :
    finiteOrbitalMeasure p (⟨fun _ => ⊥, antitone_const⟩ : DeltaN N) =
      Measure.dirac (0 : FinMat p N) := by
  unfold finiteOrbitalMeasure finiteOrbitAverage
  have heq : (fun BC : IntegralGL p N × IntegralGL p N =>
      finiteAction p BC.1 BC.2 (Matrix.diagonal (fun _ : Fin N => diagEntry p ⊥))) =
      fun _ => (0 : FinMat p N) := by
    funext BC
    simp only [diagEntry_bot, Matrix.diagonal_zero, finiteAction, Matrix.mul_zero, Matrix.zero_mul]
  rw [heq]
  simp

/-- Integration against the actual finite orbital average. -/
theorem finiteOrbitAverage_lintegral {N : ℕ} (Z : FinMat p N)
    (f : FinMat p N → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ Y, f Y ∂finiteOrbitAverage p Z) =
      ∫⁻ BC, f (finiteAction p BC.1 BC.2 Z) ∂finiteOrbitHaar p N := by
  unfold finiteOrbitAverage
  exact lintegral_map hf (continuous_finiteAction_bases p Z).measurable

/-- Haar averaging fixes every finite two-sided invariant sigma-finite matrix law. -/
theorem finiteOrbitAverage_bind_eq {N : ℕ} (μ : Measure (FinMat p N)) [SFinite μ]
    (hinv : ∀ B C : IntegralGL p N, μ.map (finiteAction p B C) = μ) :
    μ.bind (finiteOrbitAverage p) = μ := by
  apply Measure.ext
  intro A hA
  rw [Measure.bind_apply hA (measurable_finiteOrbitAverage p N).aemeasurable]
  have hinner (Z : FinMat p N) : finiteOrbitAverage p Z A =
      ∫⁻ BC, A.indicator (fun _ => (1 : ℝ≥0∞)) (finiteAction p BC.1 BC.2 Z)
        ∂finiteOrbitHaar p N := by
    rw [← finiteOrbitAverage_lintegral p Z _ (measurable_const.indicator hA)]
    exact ((lintegral_indicator_const hA 1).trans (one_mul _)).symm
  simp_rw [hinner]
  have hact : Measurable (fun z : FinMat p N × (IntegralGL p N × IntegralGL p N) =>
      finiteAction p z.2.1 z.2.2 z.1) :=
    ((continuous_finiteAction_joint p N).comp continuous_swap).measurable
  have hf : Measurable (fun z : FinMat p N × (IntegralGL p N × IntegralGL p N) =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (finiteAction p z.2.1 z.2.2 z.1)) :=
    (measurable_const.indicator hA).comp hact
  rw [lintegral_lintegral_swap hf.aemeasurable]
  have hfixed (BC : IntegralGL p N × IntegralGL p N) :
      (∫⁻ Z, A.indicator (fun _ => (1 : ℝ≥0∞)) (finiteAction p BC.1 BC.2 Z) ∂μ) = μ A := by
    rw [← lintegral_map (measurable_const.indicator hA)
      (continuous_finiteAction p BC.1 BC.2).measurable, hinv]
    exact (lintegral_indicator_const hA 1).trans (one_mul _)
  simp_rw [hfixed]
  simp only [lintegral_const, measure_univ, mul_one]

/-- Every finite invariant probability is the mixture of its actual orbital
probabilities over its actual singular-number pushforward. -/
theorem finiteInvariant_orbital_disintegration {N : ℕ} (μ : Measure (FinMat p N))
    [IsProbabilityMeasure μ]
    (hinv : ∀ B C : IntegralGL p N, μ.map (finiteAction p B C) = μ) :
    μ = (μ.map (singularNumbers p N)).bind (finiteOrbitalMeasure p) := by
  rw [Measure.bind_map (measurable_singularNumbers p N).aemeasurable
    (measurable_finiteOrbitalMeasure p N).aemeasurable]
  have heq : (fun Z : FinMat p N => finiteOrbitalMeasure p (singularNumbers p N Z)) =
      finiteOrbitAverage p := funext (fun Z => (finiteOrbitAverage_eq_orbital p Z).symm)
  rw [heq, finiteOrbitAverage_bind_eq p μ hinv]

/-- The equivalent source setwise finite orbital disintegration. -/
theorem finiteInvariant_orbital_disintegration_apply {N : ℕ} (μ : Measure (FinMat p N))
    [IsProbabilityMeasure μ]
    (hinv : ∀ B C : IntegralGL p N, μ.map (finiteAction p B C) = μ)
    (A : Set (FinMat p N)) (hA : MeasurableSet A) :
    μ A = ∫⁻ k, finiteOrbitalMeasure p k A ∂μ.map (singularNumbers p N) := by
  conv_lhs => rw [finiteInvariant_orbital_disintegration p μ hinv]
  exact Measure.bind_apply hA (measurable_finiteOrbitalMeasure p N).aemeasurable

/-- Actual finite Hua orbital disintegration, with no quotient or mixture premise. -/
theorem finiteHua_orbital_disintegration {s : ℝ} (hs : -1 < s) (N : ℕ) :
    finiteHua p s N = ((finiteHua p s N).map (singularNumbers p N)).bind
      (finiteOrbitalMeasure p) := by
  let : IsProbabilityMeasure (finiteHua p s N) := finiteHua_isProbabilityMeasure p hs N
  exact finiteInvariant_orbital_disintegration p _ (finiteHua_map_finiteAction p s)

end PadicHua
