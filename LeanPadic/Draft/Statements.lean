module

public import LeanPadic.Definitions
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Proposition interfaces for arXiv:2009.04762v2.
These definitions specify propositions. Production proofs are supplied separately. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators ENNReal Classical

namespace PadicHua.Draft

/-- §1.2 norm convention, including all integer exponents. -/
def normConvention (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ k : ℤ, ‖diagEntry p (k : Exponent)‖ = (p : ℝ) ^ k

/-- §1.2 additive volume normalization, distinct from Haar on GL. -/
def additiveHaarNormalization (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ N : ℕ, matrixHaar p N {Z | ∀ i j, ‖Z i j‖ ≤ 1} = 1

def integerHaarCompatibility (p : ℕ) [Fact p.Prime] : Prop :=
  IsProbabilityMeasure (integerHaar p) ∧
    (integerHaar p).map (fun x : ℤ_[p] => (x : ℚ_[p])) =
      (scalarHaar p).restrict {x | ‖x‖ ≤ 1}

/-- Equation (1): GL Haar has mass 1 on GL(N,Z_p), not on Mat(N,Z_p). -/
def multiplicativeHaarNormalization (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ N : ℕ, glHaar p N (integralGLSet p N) = 1

def multiplicativeHaarInvariant (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (N : ℕ) (B : (FinMat p N)ˣ),
    (glHaar p N).map (fun Z => B.val * Z) = glHaar p N ∧
      (glHaar p N).map (fun Z => Z * B.val) = glHaar p N

/-- Meaning of the tail in Definition 1.1, including the -infinity case. -/
def tailExponentIsLimit (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ k : Delta, Tendsto k.val atTop (𝓝 (tailExponent k))

/-- Infinite products used in (5), (7), (8): no default tprod value is relied on. -/
def pochhammerConvergesPositive (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ s : ℝ, -1 < s →
    Multipliable (fun j : ℕ => 1 - a p s * q p ^ j) ∧
    0 < qPochhammerInf (a p s) (q p)

/-- The partition coding, measurability and finite bounds used to transport
equation (8) to Delta are established by `PadicHua.partition_coding`. -/
def partitionCoding : Prop :=
  Function.Injective partitionParameter ∧
    Set.range partitionParameter = deltaZero ∧ Measurable partitionParameter ∧
    Countable Partition ∧
    (∀ (lam : Partition) (j : ℕ), partitionLength lam ≤ j → lam.val j = 0)

/-- Lemma 1.3, including zero/singular matrices, uniqueness of the exponents. -/
def singularNumbersExistUnique (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (N : ℕ) (Z : FinMat p N), ∃! k : DeltaN N, singularWitness p Z k

/-- Required adapter for the intrinsic minor-max definition of gamma.
This is not claimed to follow merely by definitional unfolding. -/
def gammaMatchesDefinition14 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (N : ℕ) (Z : FinMat p N) (k : DeltaN N), singularWitness p Z k →
    (gamma p N Z : ℝ) =
      ∏ j : Fin N, if (0 : Exponent) < k.val j then ‖diagEntry p (k.val j)‖ else 1

/-- Definition 1.4 and its cited normalization [38], s strictly greater than -1. -/
def finiteHuaProbability (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℝ), -1 < s → ∀ N : ℕ, 1 ≤ N → IsProbabilityMeasure (finiteHua p s N)

/-- Definition 1.4 footnote 4, meaning almost surely invertible. -/
def finiteHuaFullRank (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℝ), -1 < s → ∀ N : ℕ, 1 ≤ N →
    finiteHua p s N {Z | Z.det = 0} = 0

def finiteHuaInvariant (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℝ), -1 < s → ∀ (N : ℕ), 1 ≤ N → ∀ B C : IntegralGL p N,
    (finiteHua p s N).map (finiteAction p B C) = finiteHua p s N

/-- Measurable singular strata, required for interpreting the pushforward law. -/
def singularStrataMeasurable (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (N : ℕ) (k : DeltaN N), MeasurableSet {Z : FinMat p N | singularWitness p Z k}

/-- Proposition 3.1 p.10 on full-rank spectra; the missing singular mass is
handled by finiteHuaFullRank, rather than assigning a real value to -infinity.
This is the singleton mass of the source Sing_N pushforward, expressed without
choosing Sing_N before proving its existence/uniqueness. -/
def finiteSingularLaw31 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℝ), -1 < s → ∀ (N : ℕ), 1 ≤ N → ∀ k : IntegerSpectrum N,
    finiteHua p s N {Z | singularWitness p Z (integerSpectrumParameter k)} =
      ENNReal.ofReal (finiteSingularWeight p s N k)

/-- Proposition 1.5 (Neretin); source uses N≥1. -/
def finiteHuaConsistency (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℝ), -1 < s → ∀ N : ℕ, 1 ≤ N →
    (finiteHua p s (N + 1)).map (nextCorner p N) = finiteHua p s N

/-- Passage following Proposition 1.5: existence AND uniqueness precede choice. -/
def infiniteHuaExistsUnique (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℝ), -1 < s → ∃! μ : Measure (InfMat p), IsInfiniteHua p s μ
def infiniteHuaInvariant (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℝ) (μ : Measure (InfMat p)), -1 < s → IsInfiniteHua p s μ → IsInvariant p μ

/-- Definition 1.1 footnote: in fact bounded Z_p noise gives convergence everywhere. -/
def ergodicSeriesConverges (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Delta) (ω : Noise p) (i j : ℕ),
    Summable (fun n : ℕ => if tailExponent k < k.val n then
      diagEntry p (k.val n) * (ω (0, n, i) : ℚ_[p]) * (ω (1, n, j) : ℚ_[p]) else 0)
def ergodicLawMeasurable (p : ℕ) [Fact p.Prime] : Prop :=
  (∀ k : Delta, Measurable (randomEntry p k)) ∧
    ∀ A : Set (InfMat p), MeasurableSet A → Measurable (fun k => ergodicLaw p k A)

/-- Theorem 1.2 [18], including topology rather than only set bijectivity. -/
def classification (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ f : Delta ≃ₜ {μ : ProbabilityMeasure (InfMat p) // IsErgodic p (μ : Measure (InfMat p))},
    ∀ k : Delta, ((f k).val : Measure (InfMat p)) = ergodicLaw p k

/-- Proposition 1.6. No arbitrarily chosen ν is presumed to exist. -/
def decompositionExistsUnique (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℝ) (μ : Measure (InfMat p)), -1 < s → IsInfiniteHua p s μ →
    ∃! ν : Measure Delta, IsDecomposition p μ ν

/-- Proposition 2.1 for arbitrary invariant probability measures. -/
def invariantDecompositionExistsUnique (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ μ : Measure (InfMat p), IsProbabilityMeasure μ → IsInvariant p μ →
    ∃! ν : Measure Delta, IsDecomposition p μ ν

/-- Proposition 2.3: support on regular matrices and pushforward of the
limiting corner spectrum. The measurable extension off the regular set is
explicitly quantified; its values there are immaterial under μ. -/
def asymptoticDecomposition (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ μ : Measure (InfMat p), IsProbabilityMeasure μ → IsInvariant p μ →
    μ (regularMatrices p)ᶜ = 0 ∧
    ∃ S : InfMat p → Delta, Measurable S ∧
      (∀ᵐ Z ∂μ, CornerSpectrumConverges p Z (S Z)) ∧
      ∀ ν : Measure Delta, IsDecomposition p μ ν → μ.map S = ν

/-- Definition 1.7 and cited [27]: positivity and stochastic row/initial sums.
Real-valued sums are accompanied by nonnegativity to exclude cancellation. -/
def markovNormalizations (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ s : ℝ, -1 < s →
    (∀ x y, 0 ≤ transitionWeight p s x y) ∧
    (∀ x, ∑' y : ℕ, transitionWeight p s x y = 1) ∧
    (∀ x, 0 ≤ initialWeight p s x) ∧ (∑' x : ℕ, initialWeight p s x = 1)

/-- Full finite-history law, not merely a one-step conditional statement.
Lean time 0 corresponds to X_1 in Theorem 1.8. -/
def HasMarkovCylinderLaw (p : ℕ) [Fact p.Prime] (s : ℝ) (ρ : Measure Partition) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → ℕ),
    ρ {lam | ∀ i : Fin (n + 1), columnLength lam i.val = x i} =
      ENNReal.ofReal (initialWeight p s (x 0) *
        ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ))

/-- Formula (8): total mass is a theorem target, never built in by rescaling. -/
def partitionNormalization (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ s : ℝ, -1 < s → (∀ lam : Partition, 0 ≤ partitionWeight p s lam) ∧
    (∑' lam : Partition, ENNReal.ofReal (partitionWeight p s lam) = 1)

/-- Theorem 1.8, end-to-end existence together with unique decomposition,
support, atomic formula (8), and the full Markov-chain law. -/
def theorem18 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ s : ℝ, -1 < s →
    ∃ μ : Measure (InfMat p),
      IsInfiniteHua p s μ ∧ IsInvariant p μ ∧
      IsDecomposition p μ (explicitDecomposition p s) ∧
      (∀ ν : Measure Delta, IsDecomposition p μ ν → ν = explicitDecomposition p s) ∧
      explicitDecomposition p s (deltaZeroᶜ) = 0 ∧
      (∀ lam : Partition, explicitDecomposition p s {partitionParameter lam} =
        ENNReal.ofReal (partitionWeight p s lam)) ∧
      IsProbabilityMeasure (partitionLaw p s) ∧
      HasMarkovCylinderLaw p s (partitionLaw p s)

/-- Remark 1.10: explicit equality to Fulman's partition weights, parameters
u=p^{-s}, Q=p. The further HL polynomial interpretation [25, Thm 10]
needs its own polynomial definitions and compatibility theorem (tracked in graph). -/
def fulmanIdentification (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ s : ℝ, -1 < s → ∀ lam : Partition,
    partitionWeight p s lam = fulmanWeight ((p : ℝ) ^ (-s)) (p : ℝ) lam

/-- Remark 1.10 and [25, Theorem 10], with Macdonald q=0, t=1/p,
x_i=u/p^i, y_i=1/p^(i-1), u=p^(-s) (source indices i≥1).
Finite-variable symmetrizations and their actual limits determine the meaning;
no arbitrary polynomial law is assumed to exist. The full domain 0<u<p, including u≥1,
is covered by `PadicHua.hallLittlewood_identification` in `HallLittlewood.Principal`. -/
def hallLittlewoodIdentification (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ s : ℝ, -1 < s → ∀ lam : Partition, ∃ P Q : ℝ,
    Tendsto (fun N : ℕ => hallLittlewoodP (q p) lam N
      (fun i => (p : ℝ) ^ (-s) * q p ^ (i.val + 1))) atTop (𝓝 P) ∧
    Tendsto (fun N : ℕ => hallLittlewoodQ (q p) lam N
      (fun i => q p ^ i.val)) atTop (𝓝 Q) ∧
    partitionWeight p s lam = qPochhammerInf (a p s) (q p) * P * Q

/-- Lemma 3.2(1), the conjugate-partition identity displayed in its proof.
Zero-based j gives coefficient 2*j+1. -/
def lemma32PartitionIdentity : Prop :=
  ∀ lam : Partition,
    (∑ j ∈ Finset.range (partitionLength lam), (2 * j + 1) * lam.val j) =
      columnSquareSum lam

end PadicHua.Draft
