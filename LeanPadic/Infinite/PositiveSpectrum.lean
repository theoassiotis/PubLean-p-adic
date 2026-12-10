module

public import LeanPadic.Infinite.HaarFrames
public import LeanPadic.Singular.FrameIsometry
public import LeanPadic.Partition.Coding
public import LeanPadic.Singular.Numbers

/-! Eventual stabilization of the positive singular counts for the actual
Definition 1.1 laws attached to finite nonnegative partitions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical BigOperators NNReal
namespace PadicHua

/-- Restrict the padded partition parameter to its finite positive prefix. -/
def partitionPrefixSpectrum (lam : Partition) : DeltaN (partitionLength lam) :=
  ⟨fun j => ((lam.val j.val : ℤ) : Exponent), fun _i _j hij =>
    WithBot.coe_le_coe.mpr (Int.ofNat_le.mpr (lam.property.1 hij))⟩

theorem partition_pos_of_lt_length (lam : Partition) (j : ℕ) (hj : j < partitionLength lam) :
    0 < lam.val j := by
  by_contra h
  have hz : lam.val j = 0 := by omega
  have hbound : ∀ i, j ≤ i → lam.val i = 0 := by
    intro i hi
    have := lam.property.1 hi
    omega
  have hle : partitionLength lam ≤ j := Nat.find_min' lam.property.2 hbound
  omega

theorem tailExponent_partitionParameter (lam : Partition) :
    tailExponent (partitionParameter lam) = 0 := by
  apply tendsto_nhds_unique (tailExponent_isLimit (partitionParameter lam))
  apply tendsto_const_nhds.congr'
  apply eventually_atTop.mpr
  refine ⟨partitionLength lam, fun j hj => ?_⟩
  change (0 : Exponent) = ((lam.val j : ℤ) : Exponent)
  rw [partition_zero_of_length_le lam j hj]
  rfl

theorem partitionPrefixSpectrum_tailCount (lam : Partition) (m : ℕ) :
    spectrumTailCount (partitionPrefixSpectrum lam) (m : ℤ) = columnLength lam m := by
  unfold spectrumTailCount columnLength
  rw [Finset.card_filter, Finset.card_filter]
  simp only [partitionPrefixSpectrum, WithBot.coe_lt_coe, Int.ofNat_lt]
  rw [Fin.sum_univ_eq_sum_range (fun j => if m < lam.val j then 1 else 0) (partitionLength lam)]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1

variable (p : ℕ) [Fact p.Prime]

/-- For a finite partition, the source series is exactly its finite
positive-prefix signal plus the integral residual matrix noise. -/
theorem randomEntry_partitionParameter_finite (lam : Partition) (ω : Noise p) (i j : ℕ) :
    randomEntry p (partitionParameter lam) ω i j =
      (∑ n : Fin (partitionLength lam), diagEntry p ((lam.val n.val : ℤ) : Exponent) *
        (ω (0, n.val, i) : ℚ_[p]) * (ω (1, n.val, j) : ℚ_[p])) +
      (ω (2, i, j) : ℚ_[p]) := by
  unfold randomEntry
  rw [tailExponent_partitionParameter]
  have hsum := tsum_eq_sum (L := .unconditional ℕ) (s := Finset.range (partitionLength lam))
    (f := fun n : ℕ => if (0 : Exponent) < (partitionParameter lam).val n then
      diagEntry p ((partitionParameter lam).val n) * (ω (0, n, i) : ℚ_[p]) *
        (ω (1, n, j) : ℚ_[p]) else 0) (by
      intro n hn
      have hzero := partition_zero_of_length_le lam n (by simpa using hn)
      simp [partitionParameter, hzero])
  rw [hsum, ← Fin.sum_univ_eq_sum_range]
  simp only [partitionParameter]
  simp [diagEntry]
  apply Finset.sum_congr rfl
  intro n hn
  rw [ite_eq_left (partition_pos_of_lt_length lam n.val n.isLt)]

/-- The initial square is literally a framed finite diagonal signal plus integral noise. -/
theorem corner_randomEntry_partitionParameter (lam : Partition) (ω : Noise p) (N : ℕ) :
    corner p N (randomEntry p (partitionParameter lam) ω) =
      (Matrix.of (fun (i : Fin N) (n : Fin (partitionLength lam)) => ω (0, n.val, i.val))).map
        PadicInt.Coe.ringHom *
      Matrix.diagonal (fun n : Fin (partitionLength lam) =>
        diagEntry p ((lam.val n.val : ℤ) : Exponent)) *
      ((Matrix.of (fun (j : Fin N) (n : Fin (partitionLength lam)) => ω (1, n.val, j.val))).map
        PadicInt.Coe.ringHom).transpose +
      Matrix.of (fun i j : Fin N => (ω (2, i.val, j.val) : ℚ_[p])) := by
  ext i j
  simp only [corner, randomEntry_partitionParameter_finite, Matrix.add_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.of_apply, Matrix.map_apply, Matrix.transpose_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  change diagEntry p ((lam.val n.val : ℤ) : Exponent) *
    (ω (0, n.val, i.val) : ℚ_[p]) * (ω (1, n.val, j.val) : ℚ_[p]) =
    ((ω (0, n.val, i.val) : ℚ_[p]) * diagEntry p ((lam.val n.val : ℤ) : Exponent)) *
      (ω (1, n.val, j.val) : ℚ_[p])
  ring

/-- Once both spatial frames contain unit minors, every nonnegative scaled
energy of the actual square agrees with the finite partition prefix. -/
theorem positiveSpectrum_energy_eq_of_frames (lam : Partition) (ω : Noise p) (N : ℕ)
    (f g : Fin (partitionLength lam) → Fin N)
    (hX : IsUnit (Matrix.of (fun a b : Fin (partitionLength lam) =>
      ω (0, b.val, (f a).val))))
    (hY : IsUnit (Matrix.of (fun a b : Fin (partitionLength lam) =>
      ω (1, b.val, (g a).val)))) (m : ℕ) :
    spectrumEnergy (singularNumbers p N
      (corner p N (randomEntry p (partitionParameter lam) ω))) (m : ℤ) =
      spectrumEnergy (partitionPrefixSpectrum lam) (m : ℤ) := by
  let X : Matrix (Fin N) (Fin (partitionLength lam)) ℤ_[p] :=
    Matrix.of (fun i n => ω (0, n.val, i.val))
  let Y : Matrix (Fin N) (Fin (partitionLength lam)) ℤ_[p] :=
    Matrix.of (fun j n => ω (1, n.val, j.val))
  let d : Fin (partitionLength lam) → ℚ_[p] :=
    fun n => diagEntry p ((lam.val n.val : ℤ) : Exponent)
  let W : FinMat p N := Matrix.of (fun i j => (ω (2, i.val, j.val) : ℚ_[p]))
  have hW : ∀ i j, ‖W i j‖ ≤ 1 := fun i j => (ω (2, i.val, j.val)).property
  have hscale : ‖(p : ℚ_[p]) ^ (m : ℤ)‖ ≤ 1 := by
    rw [Padic.norm_p_zpow]
    exact zpow_le_one_of_nonpos₀ (prime_real_one_lt p).le (by omega)
  have hg := gamma_integral_frame_diagonal_smul_add_integral p X Y f g hX hY d W hW
    ((p : ℚ_[p]) ^ (m : ℤ)) hscale
  have hZ : corner p N (randomEntry p (partitionParameter lam) ω) =
      X.map PadicInt.Coe.ringHom * Matrix.diagonal d *
        (Y.map PadicInt.Coe.ringHom).transpose + W :=
    corner_randomEntry_partitionParameter p lam ω N
  rw [← hZ] at hg
  have hreal := congrArg (fun z : ℝ≥0 => (z : ℝ)) hg
  simp only [NNReal.coe_prod, NNReal.coe_max, NNReal.coe_one, coe_nnnorm, d,
    max_one_norm_scaled_diagEntry] at hreal
  rw [Finset.prod_pow_eq_pow_sum] at hreal
  have hsing := gamma_scaled_of_singularWitness p _ _
    (singularNumbers_spec p N (corner p N (randomEntry p (partitionParameter lam) ω))) (m : ℤ)
  apply (pow_right_strictMono₀ (prime_real_one_lt p)).injective
  exact hsing.symm.trans hreal

/-- Discrete energy differences recover every positive column count exactly. -/
theorem positiveSpectrum_tailCount_eq_of_frames (lam : Partition) (ω : Noise p) (N : ℕ)
    (f g : Fin (partitionLength lam) → Fin N)
    (hX : IsUnit (Matrix.of (fun a b : Fin (partitionLength lam) =>
      ω (0, b.val, (f a).val))))
    (hY : IsUnit (Matrix.of (fun a b : Fin (partitionLength lam) =>
      ω (1, b.val, (g a).val)))) (m : ℕ) :
    spectrumTailCount (singularNumbers p N
      (corner p N (randomEntry p (partitionParameter lam) ω))) (m : ℤ) =
      columnLength lam m := by
  have h0 := positiveSpectrum_energy_eq_of_frames p lam ω N f g hX hY m
  have h1 := positiveSpectrum_energy_eq_of_frames p lam ω N f g hX hY (m + 1)
  have hactual := spectrumEnergy_succ (singularNumbers p N
    (corner p N (randomEntry p (partitionParameter lam) ω))) (m : ℤ)
  have hprefix := spectrumEnergy_succ (partitionPrefixSpectrum lam) (m : ℤ)
  have hcount := partitionPrefixSpectrum_tailCount lam m
  simp only [Nat.cast_add, Nat.cast_one] at h1
  omega

/-- For every finite nonnegative partition parameter, all positive singular
counts of the actual growing corners stabilize simultaneously almost surely. -/
theorem ae_eventually_positiveSpectrum_tailCount (lam : Partition) :
    ∀ᵐ ω ∂noiseLaw p, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ m : ℕ,
      spectrumTailCount (singularNumbers p N
        (corner p N (randomEntry p (partitionParameter lam) ω))) (m : ℤ) =
        columnLength lam m := by
  filter_upwards [ae_eventually_unit_XY_frames p (partitionLength lam)] with ω hω
  obtain ⟨N0, hω⟩ := hω
  refine ⟨N0, fun N hN m => ?_⟩
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := hω N hN
  exact positiveSpectrum_tailCount_eq_of_frames p lam ω N f g hf hg m

end PadicHua
