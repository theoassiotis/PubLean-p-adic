module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.Topology.Order.WithTop
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-! Concrete definitions for arXiv:2009.04762v2. Indices start at zero in Lean.
No theorem of the paper is asserted in this module. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal Classical

namespace PadicHua

variable (p : ℕ) [Fact p.Prime]

/-- All field/ring measures use their Borel sigma algebras. -/
instance : MeasurableSpace ℚ_[p] := borel ℚ_[p]
instance : BorelSpace ℚ_[p] := ⟨rfl⟩
instance : MeasurableSpace ℤ_[p] := borel ℤ_[p]
instance : BorelSpace ℤ_[p] := ⟨rfl⟩

abbrev FinMat (N : ℕ) := Matrix (Fin N) (Fin N) ℚ_[p]
abbrev InfMat := ℕ → ℕ → ℚ_[p]
abbrev Exponent := WithBot ℤ
abbrev Delta := {k : ℕ → Exponent // Antitone k}
abbrev DeltaN (N : ℕ) := {k : Fin N → Exponent // Antitone k}

instance : MeasurableSpace Exponent := borel Exponent
instance : BorelSpace Exponent := ⟨rfl⟩

/-- Paper's p^{-k}; the -infinity exponent means a zero diagonal entry. -/
def diagEntry : Exponent → ℚ_[p]
  | ⊥ => 0
  | (k : ℤ) => (p : ℚ_[p]) ^ (-k)

def corner (N : ℕ) (Z : InfMat p) : FinMat p N := fun i j => Z i j
def nextCorner (N : ℕ) (Z : FinMat p (N + 1)) : FinMat p N :=
  fun i j => Z i.castSucc j.castSucc

/-- Compact unit ball used to FIX the additive Haar normalization. -/
def unitBall : TopologicalSpace.PositiveCompacts ℚ_[p] where
  carrier := Metric.closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  interior_nonempty' := ⟨0, mem_interior_iff_mem_nhds.mpr
    (Metric.closedBall_mem_nhds 0 zero_lt_one)⟩

def scalarHaar : Measure ℚ_[p] := Measure.addHaarMeasure (unitBall p)
def matrixHaar (N : ℕ) : Measure (FinMat p N) :=
  Measure.pi (fun _ => Measure.pi (fun _ => scalarHaar p))

/-- Haar probability on the compact additive group Z_p. -/
def integerHaar : Measure ℤ_[p] :=
  Measure.addHaarMeasure
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by simp }

def qPochhammer (a q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - a * q ^ j)
def qPochhammerInf (a q : ℝ) : ℝ := ∏' j : ℕ, (1 - a * q ^ j)
def q : ℝ := (p : ℝ)⁻¹
def a (s : ℝ) : ℝ := (p : ℝ) ^ (-1 - s)

/-- A finite, intrinsic construction: maximum norm of ALL square minors,
including the empty minor (determinant 1). Repeated indices cause no problem.
Its equality with Definition 1.4's product is an explicit open adapter target. -/
def gamma (N : ℕ) (Z : FinMat p N) : ℝ≥0 :=
  Finset.univ.sup fun r : Fin (N + 1) =>
    Finset.univ.sup fun f : Fin r.val → Fin N =>
      Finset.univ.sup fun g : Fin r.val → Fin N => ‖(Z.submatrix f g).det‖₊

def huaConstant (s : ℝ) (N : ℕ) : ℝ :=
  qPochhammer (a p s) (q p) N ^ 2 / qPochhammer (a p s) (q p) (2 * N)
def huaDensity (s : ℝ) (N : ℕ) (Z : FinMat p N) : ℝ≥0∞ :=
  ENNReal.ofReal (huaConstant p s N * (gamma p N Z : ℝ) ^ (-s - 2 * N))
def finiteHua (s : ℝ) (N : ℕ) : Measure (FinMat p N) :=
  (matrixHaar p N).withDensity (huaDensity p s N)

abbrev IntegralGL (N : ℕ) := (Matrix (Fin N) (Fin N) ℤ_[p])ˣ
def rationalMatrix {N : ℕ} (B : IntegralGL p N) : FinMat p N :=
  fun i j => ((B.val i j : ℤ_[p]) : ℚ_[p])

/-- Equation (1), multiplicative Haar on GL embedded in the full matrix space.
Zero determinant is excluded explicitly, including in the zero-dimensional case. -/
def glHaar (N : ℕ) : Measure (FinMat p N) :=
  (matrixHaar p N).withDensity (fun Z =>
    if Z.det = 0 then 0 else ENNReal.ofReal
      ((qPochhammer (q p) (q p) N)⁻¹ * ‖Z.det‖ ^ (-(N : ℤ))))
def integralGLSet (N : ℕ) : Set (FinMat p N) :=
  {Z | ∃ B : IntegralGL p N, rationalMatrix p B = Z}
def singularWitness {N : ℕ} (Z : FinMat p N) (k : DeltaN N) : Prop :=
  ∃ B C : IntegralGL p N,
    Z = rationalMatrix p B * Matrix.diagonal (fun j => diagEntry p (k.val j)) *
      rationalMatrix p C

/-- Full-rank integer spectra; bottom-containing tuples need separate zero mass. -/
abbrev IntegerSpectrum (N : ℕ) := {k : Fin N → ℤ // Antitone k}
def integerSpectrumParameter {N : ℕ} (k : IntegerSpectrum N) : DeltaN N :=
  ⟨fun j => (k.val j : Exponent), fun _ _ h => WithBot.coe_le_coe.mpr (k.property h)⟩
def finiteMultiplicity {N : ℕ} (k : IntegerSpectrum N) (i : ℤ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => k.val j = i)).card
def finiteSingularWeight (s : ℝ) (N : ℕ) (k : IntegerSpectrum N) : ℝ :=
  huaConstant p s N * (p : ℝ) ^
    (-(s + 2 * N) * (∑ j : Fin N, max (k.val j : ℝ) 0) -
      ∑ j : Fin N, (2 * (j.val : ℝ) + 1 - 2 * N) * (k.val j : ℝ)) *
    qPochhammer (q p) (q p) N ^ 2 /
      ∏ i ∈ Finset.univ.image k.val, qPochhammer (q p) (q p) (finiteMultiplicity k i)

def leftAction {N : ℕ} (B : IntegralGL p N) (Z : InfMat p) : InfMat p :=
  fun i j => if hi : i < N then
    ∑ b : Fin N, rationalMatrix p B ⟨i, hi⟩ b * Z b j else Z i j
def rightAction {N : ℕ} (C : IntegralGL p N) (Z : InfMat p) : InfMat p :=
  fun i j => if hj : j < N then
    ∑ b : Fin N, Z i b * rationalMatrix p C⁻¹ b ⟨j, hj⟩ else Z i j
def action {N : ℕ} (B C : IntegralGL p N) (Z : InfMat p) : InfMat p :=
  leftAction p B (rightAction p C Z)
def finiteAction {N : ℕ} (B C : IntegralGL p N) (Z : FinMat p N) : FinMat p N :=
  rationalMatrix p B * Z * rationalMatrix p C⁻¹
def IsInvariant (μ : Measure (InfMat p)) : Prop :=
  ∀ (N : ℕ) (B C : IntegralGL p N), μ.map (action p B C) = μ
def IsErgodic (μ : Measure (InfMat p)) : Prop :=
  IsProbabilityMeasure μ ∧ IsInvariant p μ ∧
    ∀ A : Set (InfMat p), MeasurableSet A →
      (∀ (N : ℕ) (B C : IntegralGL p N), (action p B C) ⁻¹' A = A) →
      μ A = 0 ∨ μ Aᶜ = 0

/-- All finite nonempty corners; no arbitrary choice of an infinite measure. -/
def IsInfiniteHua (s : ℝ) (μ : Measure (InfMat p)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ N : ℕ, 1 ≤ N → μ.map (corner p N) = finiteHua p s N

/-- Relational definition avoids selecting unconstructed singular numbers. -/
def CornerSpectrumConverges (Z : InfMat p) (k : Delta) : Prop :=
  ∃ κ : (N : ℕ) → DeltaN N,
    (∀ N : ℕ, singularWitness p (corner p N Z) (κ N)) ∧
    ∀ j : ℕ, Tendsto (fun N : ℕ => if h : j < N then (κ N).val ⟨j, h⟩ else ⊥)
      atTop (𝓝 (k.val j))
def regularMatrices : Set (InfMat p) := {Z | ∃ k : Delta, CornerSpectrumConverges p Z k}

def tailExponent (k : Delta) : Exponent := sInf (Set.range k.val)
abbrev NoiseIndex := Fin 3 × ℕ × ℕ
abbrev Noise := NoiseIndex → ℤ_[p]
def noiseLaw : Measure (Noise p) := Measure.infinitePi (fun _ => integerHaar p)
def randomEntry (k : Delta) (ω : Noise p) (i j : ℕ) : ℚ_[p] :=
  (∑' n : ℕ, if tailExponent k < k.val n then
    diagEntry p (k.val n) * (ω (0, n, i) : ℚ_[p]) * (ω (1, n, j) : ℚ_[p]) else 0) +
    diagEntry p (tailExponent k) * (ω (2, i, j) : ℚ_[p])
def ergodicLaw (k : Delta) : Measure (InfMat p) :=
  (noiseLaw p).map (randomEntry p k)

def IsDecomposition (μ : Measure (InfMat p)) (ν : Measure Delta) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ A : Set (InfMat p), MeasurableSet A →
      μ A = ∫⁻ k, ergodicLaw p k A ∂ν

/-- Delta_0 as a subset of the full ergodic parameter space, NOT all Delta. -/
def deltaZero : Set Delta :=
  {k | (∀ j, (0 : Exponent) ≤ k.val j) ∧ ∃ M, ∀ j, M ≤ j → k.val j = 0}

/-- A partition: decreasing natural parts, padded with zeros. -/
abbrev Partition := {k : ℕ → ℕ // Antitone k ∧ ∃ M, ∀ j, M ≤ j → k j = 0}
def partitionParameter (lam : Partition) : Delta :=
  ⟨fun j => ((lam.val j : ℤ) : Exponent), fun _ _ h => by
    apply WithBot.coe_le_coe.mpr
    exact_mod_cast lam.property.1 h⟩
def partitionLength (lam : Partition) : ℕ := by
  classical
  exact Nat.find lam.property.2
def partitionHeight (lam : Partition) : ℕ := lam.val 0
def multiplicity (lam : Partition) (i : ℕ) : ℕ :=
  ((Finset.range (partitionLength lam)).filter (fun j => lam.val j = i)).card
/-- X_{i+1} in the paper, so i=0 counts strictly positive parts. -/
def columnLength (lam : Partition) (i : ℕ) : ℕ :=
  ((Finset.range (partitionLength lam)).filter (fun j => i + 1 ≤ lam.val j)).card
def partitionSize (lam : Partition) : ℕ :=
  ∑ j ∈ Finset.range (partitionLength lam), lam.val j
def columnSquareSum (lam : Partition) : ℕ :=
  ∑ i ∈ Finset.range (partitionHeight lam), columnLength lam i ^ 2

def transitionWeight (s : ℝ) (x y : ℕ) : ℝ :=
  if y ≤ x then
    (p : ℝ) ^ (-(y : ℝ)^2 - s * y) *
      qPochhammer (q p) (q p) x * qPochhammer (a p s) (q p) x /
      (qPochhammer (q p) (q p) y * qPochhammer (q p) (q p) (x - y) *
        qPochhammer (a p s) (q p) y)
  else 0
def initialWeight (s : ℝ) (x : ℕ) : ℝ :=
  (p : ℝ) ^ (-(x : ℝ)^2 - s * x) * qPochhammerInf (a p s) (q p) /
    (qPochhammer (q p) (q p) x * qPochhammer (a p s) (q p) x)

/-- Formula (8), as a real weight, before proving positivity/total mass. -/
def partitionWeight (s : ℝ) (lam : Partition) : ℝ :=
  qPochhammerInf (a p s) (q p) *
    (p : ℝ) ^ (-(columnSquareSum lam : ℝ) - s * partitionSize lam) /
      ∏ i ∈ Finset.range (partitionHeight lam),
        qPochhammer (q p) (q p) (multiplicity lam (i + 1))
def partitionLaw (s : ℝ) : Measure Partition :=
  Measure.sum (fun lam : Partition => ENNReal.ofReal (partitionWeight p s lam) • Measure.dirac lam)
def explicitDecomposition (s : ℝ) : Measure Delta :=
  (partitionLaw p s).map partitionParameter

/-- Fulman's M_(u,Q) mass formula (Remark 1.10). Q is the finite-field
parameter p, whereas the q-Pochhammer base and HL parameter are 1/p. -/
def fulmanWeight (u Q : ℝ) (lam : Partition) : ℝ :=
  qPochhammerInf (u / Q) Q⁻¹ * u ^ partitionSize lam /
    (Q ^ columnSquareSum lam * ∏ i ∈ Finset.range (partitionHeight lam),
      qPochhammer Q⁻¹ Q⁻¹ (multiplicity lam (i + 1)))

/-- Multiplicity among the first N padded parts, INCLUDING zero parts. -/
def multiplicityWithin (lam : Partition) (N i : ℕ) : ℕ :=
  ((Finset.range N).filter (fun j => lam.val j = i)).card

/-- Standard v_lambda(t) in N variables; zero multiplicity is essential. -/
def hallLittlewoodV (t : ℝ) (lam : Partition) (N : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (partitionHeight lam + 1),
    ∏ j ∈ Finset.range (multiplicityWithin lam N i), (1 - t ^ (j + 1)) / (1 - t)

/-- Hall–Littlewood P, finite-variable symmetrization definition. We only use
distinct positive geometric alphabets, so no division-by-zero extension is needed. -/
def hallLittlewoodP (t : ℝ) (lam : Partition) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  if partitionLength lam ≤ N then
    (∑ σ : Equiv.Perm (Fin N),
      (∏ i : Fin N, x (σ i) ^ lam.val i.val) *
        ∏ i : Fin N, ∏ j : Fin N,
          if i < j then (x (σ i) - t * x (σ j)) / (x (σ i) - x (σ j)) else 1) /
      hallLittlewoodV t lam N
  else 0

def hallLittlewoodB (t : ℝ) (lam : Partition) : ℝ :=
  ∏ i ∈ Finset.range (partitionHeight lam),
    qPochhammer t t (multiplicity lam (i + 1))
def hallLittlewoodQ (t : ℝ) (lam : Partition) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  hallLittlewoodB t lam * hallLittlewoodP t lam N x

end PadicHua
