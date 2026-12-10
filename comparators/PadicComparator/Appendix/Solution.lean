module

public import LeanPadic

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators ENNReal Classical

namespace PadicHua.ComparatorTargets
variable (p : ℕ) [Fact p.Prime]

def checked_finiteJointColumnInitialWeight (s : ℝ) (N a b : ℕ) : ℝ :=
  if a + b ≤ N then
    (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
      ((p : ℝ) ^ (-(a : ℝ) ^ 2 - s * a) /
        (qPochhammer (q p) (q p) a * qPochhammer (PadicHua.a p s) (q p) a)) *
      ((p : ℝ) ^ (-(b : ℝ) ^ 2) / qPochhammer (q p) (q p) b ^ 2) /
      qPochhammer (q p) (q p) (N - (a + b))
  else 0

def checked_finiteJointSourcePiWeight (s : ℝ) (N x : ℕ) : ℝ :=
  if x ≤ N then
    (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
      ((p : ℝ) ^ (-((N - x : ℕ) : ℝ) ^ 2 - s * ((N - x : ℕ) : ℝ)) /
        (qPochhammer (q p) (q p) x ^ 2 * qPochhammer (q p) (q p) (N - x) *
          qPochhammer (PadicHua.a p s) (q p) (N - x))) else 0

theorem bottomSpectrumNull (s : ℝ) (N : ℕ) :
    ((finiteHua p s N).map (singularNumbers p N))
      {k | ∃ j : Fin N, k.val j = ⊥} = 0 := singularNumbers_law_bottom p s N

theorem signedSpectrumWeight (p : ℕ) [Fact p.Prime] (s : ℝ) {N : ℕ}
    (k : IntegerSpectrum N) :
    finiteSingularWeight p s N k =
      huaConstant p s N * (p : ℝ) ^
        (-s * (partitionSize (positiveSpectrumPartition k) : ℝ) -
          (columnSquareSum (positiveSpectrumPartition k) : ℝ) -
          (columnSquareSum (negativeSpectrumPartition k) : ℝ)) *
        qPochhammer (q p) (q p) N ^ 2 /
        (qPochhammer (q p) (q p) (N - (partitionLength (positiveSpectrumPartition k) +
          partitionLength (negativeSpectrumPartition k))) *
          hallLittlewoodB (q p) (positiveSpectrumPartition k) *
          hallLittlewoodB (q p) (negativeSpectrumPartition k)) := finiteSingularWeight_signed p s k

theorem jointFiniteHistories {s : ℝ} (hs : -1 < s)
    (N n m : ℕ) (x : Fin (n + 1) → ℕ) (y : Fin (m + 1) → ℕ) :
    finiteHua p s N {Z |
      (∀ i : Fin (n + 1), spectrumTailCount (singularNumbers p N Z) (i.val : ℤ) = x i) ∧
      (∀ i : Fin (m + 1), spectrumNegativeColumnCount (singularNumbers p N Z) i.val = y i)} =
      ENNReal.ofReal (checked_finiteJointColumnInitialWeight p s N (x 0) (y 0) *
        (∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) *
        (∏ i : Fin m, transitionWeight p 0 (y i.castSucc) (y i.succ))) := finiteHua_jointColumn_cylinder p hs N n m x y

theorem nonnegativeStartFactor {s : ℝ} (hs : -1 < s)
    (N a b : ℕ) (hab : a + b ≤ N) :
    checked_finiteJointColumnInitialWeight p s N a b =
      finiteTildeWeight p s N (N - b) * transitionWeight p s (N - b) a := finiteJointColumnInitialWeight_source34 p hs N a b hab

theorem nonpositiveStartFactor {s : ℝ} (hs : -1 < s)
    (N a b : ℕ) (hab : a + b ≤ N) :
    checked_finiteJointColumnInitialWeight p s N a b =
      checked_finiteJointSourcePiWeight p s N (N - a) * transitionWeight p 0 (N - a) b := finiteJointColumnInitialWeight_source35_literal p hs N a b hab

theorem positiveColumnsStable (κ : (N : ℕ) → DeltaN N) (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) :
    ∀ᶠ N in atTop, ∀ i : ℕ, finiteColumnLength (κ N) i = columnLength lam i := finiteColumnLength_eventually_eq κ lam hκ

theorem positiveMultiplicitiesStable (κ : (N : ℕ) → DeltaN N)
    (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) :
    ∀ᶠ N in atTop, ∀ i : ℕ,
      finitePositiveMultiplicity (κ N) i = multiplicity lam (i + 1) := finitePositiveMultiplicity_eventually_eq κ lam hκ

theorem fixedOrbitalLimit (κ : (N : ℕ) → DeltaN N) (k : Delta) :
    Tendsto (fun N => (paddedFiniteOrbitalMeasure p (κ N)).toProbabilityMeasure) atTop
      (𝓝 (ergodicLaw p k).toProbabilityMeasure) ↔
      ∀ j, Tendsto (fun N => paddedFiniteSpectrum (κ N) j) atTop (𝓝 (k.val j)) := tendsto_paddedFiniteOrbitalMeasure_iff p κ k

theorem regularSupport (μ : Measure (InfMat p)) [IsProbabilityMeasure μ]
    (hinv : IsInvariant p μ) : μ (regularMatrices p)ᶜ = 0 := invariant_regularMatrices_compl p μ hinv

theorem limitingSpectrumPushforward (μ : Measure (InfMat p))
    (ν : Measure Delta) (h : IsDecomposition p μ ν) :
    μ.map (boundedCornerSpectrum p) = ν := isDecomposition_map_boundedCornerSpectrum p μ ν h

theorem check_integerSpectrum_positive_weighted_multiplicity {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, if 0 < k.val j then k.val j * (2 * (j.val : ℤ) + 1) else 0) =
      ∑ i ∈ Finset.range (partitionHeight (positiveSpectrumPartition k)),
        ((∑ m ∈ Finset.Icc (i + 1) (partitionHeight (positiveSpectrumPartition k)),
          finiteMultiplicity k (m : ℤ)) : ℤ) ^ 2 := integerSpectrum_positive_weighted_multiplicity k

theorem check_integerSpectrum_negative_weighted_multiplicity {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, if k.val j ≤ 0 then
      k.val j * (2 * (j.val : ℤ) + 1 - 2 * N) else 0) =
      ∑ i ∈ Finset.range (partitionHeight (negativeSpectrumPartition k)),
        ((∑ m ∈ Finset.Icc (i + 1) (partitionHeight (negativeSpectrumPartition k)),
          finiteMultiplicity k (-(m : ℤ))) : ℤ) ^ 2 := integerSpectrum_negative_weighted_multiplicity k

theorem check_integerSpectrum_positive_mass_signed {N : ℕ} (k : IntegerSpectrum N) :
    (∑ j : Fin N, if 0 < k.val j then k.val j else 0) =
      ∑ i ∈ Finset.range (partitionHeight (positiveSpectrumPartition k)),
        (i + 1 : ℤ) * finiteMultiplicity k (i + 1 : ℤ) := integerSpectrum_positive_mass_signed k

theorem positiveCountWeakLimit (p : ℕ) [Fact p.Prime] (s : ℝ) [hs : Fact (-1 < s)] :
    Tendsto (fun N : ℕ =>
      ((finiteHua p s N).map
        (fun Z => spectrumTailCount (singularNumbers p N Z) 0)).toProbabilityMeasure)
      atTop (𝓝 ((initialMeasure p s).toProbabilityMeasure)) := by
  convert tendsto_finitePositiveInitialMeasure p s using 1
  funext N
  apply Subtype.ext
  exact finiteHua_map_firstPositiveColumn p hs.out N

theorem indecomposability (μ : Measure (InfMat p)) :
    IsErgodic p μ ↔
      (IsProbabilityMeasure μ ∧ IsInvariant p μ ∧
        ∀ t : ℝ, 0 < t → t < 1 → ∀ μ1 μ2 : Measure (InfMat p),
          IsProbabilityMeasure μ1 → IsInvariant p μ1 →
          IsProbabilityMeasure μ2 → IsInvariant p μ2 →
          μ = ENNReal.ofReal t • μ1 + ENNReal.ofReal (1 - t) • μ2 →
          μ1 = μ ∧ μ2 = μ) := isErgodic_iff_isIndecomposable p μ

end PadicHua.ComparatorTargets
