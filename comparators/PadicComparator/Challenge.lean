module

public import LeanPadic.Definitions
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Intentional challenge proof placeholders. This module stays outside the production library. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators ENNReal Classical

namespace PadicHua.ComparatorTargets

theorem normConvention (p : ℕ) [Fact p.Prime] :
  ∀ k : ℤ, ‖diagEntry p (k : Exponent)‖ = (p : ℝ) ^ k := by sorry

theorem additiveHaarNormalization (p : ℕ) [Fact p.Prime] :
  ∀ N : ℕ, matrixHaar p N {Z | ∀ i j, ‖Z i j‖ ≤ 1} = 1 := by sorry

theorem integerHaarCompatibility (p : ℕ) [Fact p.Prime] :
  IsProbabilityMeasure (integerHaar p) ∧
    (integerHaar p).map (fun x : ℤ_[p] => (x : ℚ_[p])) =
      (scalarHaar p).restrict {x | ‖x‖ ≤ 1} := by sorry

theorem multiplicativeHaarNormalization (p : ℕ) [Fact p.Prime] :
  ∀ N : ℕ, glHaar p N (integralGLSet p N) = 1 := by sorry

theorem multiplicativeHaarInvariant (p : ℕ) [Fact p.Prime] :
  ∀ (N : ℕ) (B : (FinMat p N)ˣ),
    (glHaar p N).map (fun Z => B.val * Z) = glHaar p N ∧
      (glHaar p N).map (fun Z => Z * B.val) = glHaar p N := by sorry

theorem tailExponentIsLimit (p : ℕ) [Fact p.Prime] :
  ∀ k : Delta, Tendsto k.val atTop (𝓝 (tailExponent k)) := by sorry

theorem pochhammerConvergesPositive (p : ℕ) [Fact p.Prime] :
  ∀ s : ℝ, -1 < s →
    Multipliable (fun j : ℕ => 1 - a p s * q p ^ j) ∧
    0 < qPochhammerInf (a p s) (q p) := by sorry

theorem partitionCoding :
  Function.Injective partitionParameter ∧
    Set.range partitionParameter = deltaZero ∧ Measurable partitionParameter ∧
    Countable Partition ∧
    (∀ (lam : Partition) (j : ℕ), partitionLength lam ≤ j → lam.val j = 0) := by sorry

theorem singularNumbersExistUnique (p : ℕ) [Fact p.Prime] :
  ∀ (N : ℕ) (Z : FinMat p N), ∃! k : DeltaN N, singularWitness p Z k := by sorry

theorem gammaMatchesDefinition14 (p : ℕ) [Fact p.Prime] :
  ∀ (N : ℕ) (Z : FinMat p N) (k : DeltaN N), singularWitness p Z k →
    (gamma p N Z : ℝ) =
      ∏ j : Fin N, if (0 : Exponent) < k.val j then ‖diagEntry p (k.val j)‖ else 1 := by sorry

theorem finiteHuaProbability (p : ℕ) [Fact p.Prime] :
  ∀ (s : ℝ), -1 < s → ∀ N : ℕ, 1 ≤ N → IsProbabilityMeasure (finiteHua p s N) := by sorry

theorem finiteHuaFullRank (p : ℕ) [Fact p.Prime] :
  ∀ (s : ℝ), -1 < s → ∀ N : ℕ, 1 ≤ N →
    finiteHua p s N {Z | Z.det = 0} = 0 := by sorry

theorem finiteHuaInvariant (p : ℕ) [Fact p.Prime] :
  ∀ (s : ℝ), -1 < s → ∀ (N : ℕ), 1 ≤ N → ∀ B C : IntegralGL p N,
    (finiteHua p s N).map (finiteAction p B C) = finiteHua p s N := by sorry

theorem singularStrataMeasurable (p : ℕ) [Fact p.Prime] :
  ∀ (N : ℕ) (k : DeltaN N), MeasurableSet {Z : FinMat p N | singularWitness p Z k} := by sorry

theorem finiteSingularLaw31 (p : ℕ) [Fact p.Prime] :
  ∀ (s : ℝ), -1 < s → ∀ (N : ℕ), 1 ≤ N → ∀ k : IntegerSpectrum N,
    finiteHua p s N {Z | singularWitness p Z (integerSpectrumParameter k)} =
      ENNReal.ofReal (finiteSingularWeight p s N k) := by sorry

theorem finiteHuaConsistency (p : ℕ) [Fact p.Prime] :
  ∀ (s : ℝ), -1 < s → ∀ N : ℕ, 1 ≤ N →
    (finiteHua p s (N + 1)).map (nextCorner p N) = finiteHua p s N := by sorry

theorem infiniteHuaExistsUnique (p : ℕ) [Fact p.Prime] :
  ∀ (s : ℝ), -1 < s → ∃! μ : Measure (InfMat p), IsInfiniteHua p s μ := by sorry

theorem infiniteHuaInvariant (p : ℕ) [Fact p.Prime] :
  ∀ (s : ℝ) (μ : Measure (InfMat p)), -1 < s → IsInfiniteHua p s μ → IsInvariant p μ := by sorry

theorem ergodicSeriesConverges (p : ℕ) [Fact p.Prime] :
  ∀ (k : Delta) (ω : Noise p) (i j : ℕ),
    Summable (fun n : ℕ => if tailExponent k < k.val n then
      diagEntry p (k.val n) * (ω (0, n, i) : ℚ_[p]) * (ω (1, n, j) : ℚ_[p]) else 0) := by sorry

theorem ergodicLawMeasurable (p : ℕ) [Fact p.Prime] :
  (∀ k : Delta, Measurable (randomEntry p k)) ∧
    ∀ A : Set (InfMat p), MeasurableSet A → Measurable (fun k => ergodicLaw p k A) := by sorry

theorem classification (p : ℕ) [Fact p.Prime] :
  ∃ f : Delta ≃ₜ {μ : ProbabilityMeasure (InfMat p) // IsErgodic p (μ : Measure (InfMat p))},
    ∀ k : Delta, ((f k).val : Measure (InfMat p)) = ergodicLaw p k := by sorry

theorem decompositionExistsUnique (p : ℕ) [Fact p.Prime] :
  ∀ (s : ℝ) (μ : Measure (InfMat p)), -1 < s → IsInfiniteHua p s μ →
    ∃! ν : Measure Delta, IsDecomposition p μ ν := by sorry

theorem invariantDecompositionExistsUnique (p : ℕ) [Fact p.Prime] :
  ∀ μ : Measure (InfMat p), IsProbabilityMeasure μ → IsInvariant p μ →
    ∃! ν : Measure Delta, IsDecomposition p μ ν := by sorry

theorem asymptoticDecomposition (p : ℕ) [Fact p.Prime] :
  ∀ μ : Measure (InfMat p), IsProbabilityMeasure μ → IsInvariant p μ →
    μ (regularMatrices p)ᶜ = 0 ∧
    ∃ S : InfMat p → Delta, Measurable S ∧
      (∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) ∧
      ∀ ν : Measure Delta, IsDecomposition p μ ν → μ.map S = ν := by sorry

theorem markovNormalizations (p : ℕ) [Fact p.Prime] :
  ∀ s : ℝ, -1 < s →
    (∀ x y, 0 ≤ transitionWeight p s x y) ∧
    (∀ x, ∑' y : ℕ, transitionWeight p s x y = 1) ∧
    (∀ x, 0 ≤ initialWeight p s x) ∧ (∑' x : ℕ, initialWeight p s x = 1) := by sorry

theorem markovCylinderLaw (p : ℕ) [Fact p.Prime] :
  ∀ s : ℝ, -1 < s →
    ∀ (n : ℕ) (x : Fin (n + 1) → ℕ),
      partitionLaw p s {lam | ∀ i : Fin (n + 1), columnLength lam i.val = x i} =
        ENNReal.ofReal (initialWeight p s (x 0) *
          ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) := by sorry

theorem partitionNormalization (p : ℕ) [Fact p.Prime] :
  ∀ s : ℝ, -1 < s → (∀ lam : Partition, 0 ≤ partitionWeight p s lam) ∧
    (∑' lam : Partition, ENNReal.ofReal (partitionWeight p s lam) = 1) := by sorry

theorem theorem18 (p : ℕ) [Fact p.Prime] :
  ∀ s : ℝ, -1 < s →
    ∃ μ : Measure (InfMat p),
      IsInfiniteHua p s μ ∧ IsInvariant p μ ∧
      IsDecomposition p μ (explicitDecomposition p s) ∧
      (∀ ν : Measure Delta, IsDecomposition p μ ν → ν = explicitDecomposition p s) ∧
      explicitDecomposition p s (deltaZeroᶜ) = 0 ∧
      (∀ lam : Partition, explicitDecomposition p s {partitionParameter lam} =
        ENNReal.ofReal (partitionWeight p s lam)) ∧
      IsProbabilityMeasure (partitionLaw p s) ∧
      (∀ (n : ℕ) (x : Fin (n + 1) → ℕ),
        partitionLaw p s {lam | ∀ i : Fin (n + 1), columnLength lam i.val = x i} =
          ENNReal.ofReal (initialWeight p s (x 0) *
            ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ))) := by sorry

theorem fulmanIdentification (p : ℕ) [Fact p.Prime] :
  ∀ s : ℝ, -1 < s → ∀ lam : Partition,
    partitionWeight p s lam = fulmanWeight ((p : ℝ) ^ (-s)) (p : ℝ) lam := by sorry

theorem hallLittlewoodIdentification (p : ℕ) [Fact p.Prime] :
  ∀ s : ℝ, -1 < s → ∀ lam : Partition, ∃ P Q : ℝ,
    Tendsto (fun N : ℕ => hallLittlewoodP (q p) lam N
      (fun i => (p : ℝ) ^ (-s) * q p ^ (i.val + 1))) atTop (𝓝 P) ∧
    Tendsto (fun N : ℕ => hallLittlewoodQ (q p) lam N
      (fun i => q p ^ i.val)) atTop (𝓝 Q) ∧
    partitionWeight p s lam = qPochhammerInf (a p s) (q p) * P * Q := by sorry

theorem lemma32PartitionIdentity :
  ∀ lam : Partition,
    (∑ j ∈ Finset.range (partitionLength lam), (2 * j + 1) * lam.val j) =
      columnSquareSum lam := by sorry

end PadicHua.ComparatorTargets
