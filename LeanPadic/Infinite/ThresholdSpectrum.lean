module

public import LeanPadic.Infinite.HaarFrames
public import LeanPadic.Singular.FrameIsometry
public import LeanPadic.Singular.Numbers

/-! Finite positive-threshold singular counts above an arbitrary source tail. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical BigOperators NNReal
namespace PadicHua

/-- Above the tail, the strict upper coordinates form a finite initial segment. -/
theorem exists_spectrum_threshold_prefix (k : Delta) (m : ℤ)
    (hm : tailExponent k < (m : Exponent)) :
    ∃ r : ℕ, ∀ n : ℕ, n < r ↔ (m : Exponent) < k.val n := by
  have hevent : ∀ᶠ n in atTop, k.val n < (m : Exponent) :=
    (tailExponent_isLimit k).eventually (Iio_mem_nhds hm)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hevent
  have hex : ∃ n, k.val n ≤ (m : Exponent) := ⟨R, (hR R le_rfl).le⟩
  let r := Nat.find hex
  refine ⟨r, fun n => ?_⟩
  constructor
  · intro hn
    exact lt_of_not_ge (Nat.find_min hex hn)
  · intro hn
    by_contra hnr
    have hle : k.val n ≤ (m : Exponent) :=
      (k.property (show r ≤ n by omega)).trans (Nat.find_spec hex)
    exact (not_lt_of_ge hle) hn

/-- Any bounded summable p-adic series remains in the closed unit ball. -/
theorem norm_tsum_le_one_of_forall {p : ℕ} [Fact p.Prime]
    (f : ℕ → ℚ_[p]) (hf : Summable f) (h : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑' n, f n‖ ≤ 1 := by
  apply (isClosed_le continuous_norm continuous_const).mem_of_tendsto hf.hasSum
  apply Eventually.of_forall
  intro s
  change ‖∑ n ∈ s, f n‖₊ ≤ (1 : ℝ≥0)
  exact IsUltrametricDist.nnnorm_sum_le_of_forall_le (fun n _ => h n)

variable (p : ℕ) [Fact p.Prime]

theorem norm_scaled_diagEntry_le_one_of_le (m : ℤ) (e : Exponent)
    (he : e ≤ (m : Exponent)) : ‖(p : ℚ_[p]) ^ m * diagEntry p e‖ ≤ 1 := by
  have hc : clippedExponent m e = 0 := by
    cases e using WithBot.recBotCoe with
    | bot => rfl
    | coe e =>
      simp only [WithBot.coe_le_coe] at he
      simp only [clippedExponent, Int.toNat_eq_zero]
      omega
  have h := max_one_norm_scaled_diagEntry p m e
  rw [hc, pow_zero] at h
  exact (le_max_right _ _).trans h.le

/-- The exact source summand, retained as a helper for finite-prefix decomposition. -/
def thresholdSourceTerm (k : Delta) (ω : Noise p) (i j n : ℕ) : ℚ_[p] :=
  if tailExponent k < k.val n then
    diagEntry p (k.val n) * (ω (0, n, i) : ℚ_[p]) * (ω (1, n, j) : ℚ_[p]) else 0

/-- The exact remainder after a finite initial block of the source series,
scaled by an arbitrary integral power of the prime. -/
def thresholdRemainder (k : Delta) (ω : Noise p) (r : ℕ) (a : ℤ) (i j : ℕ) : ℚ_[p] :=
  (p : ℚ_[p]) ^ a * ((∑' n : ℕ, thresholdSourceTerm p k ω i j (n + r)) +
    diagEntry p (tailExponent k) * (ω (2, i, j) : ℚ_[p]))

theorem randomEntry_threshold_prefix (k : Delta) (m : ℤ)
    (hm : tailExponent k < (m : Exponent)) (r : ℕ)
    (hr : ∀ n : ℕ, n < r ↔ (m : Exponent) < k.val n) (ω : Noise p) (i j : ℕ) :
    randomEntry p k ω i j =
      (∑ n : Fin r, diagEntry p (k.val n.val) * (ω (0, n.val, i) : ℚ_[p]) *
        (ω (1, n.val, j) : ℚ_[p])) +
      ((∑' n : ℕ, thresholdSourceTerm p k ω i j (n + r)) +
        diagEntry p (tailExponent k) * (ω (2, i, j) : ℚ_[p])) := by
  have hs : Summable (thresholdSourceTerm p k ω i j) := ergodicSeries_converges p k ω i j
  have hfirst : (∑ n ∈ Finset.range r, thresholdSourceTerm p k ω i j n) =
      ∑ n : Fin r, diagEntry p (k.val n.val) * (ω (0, n.val, i) : ℚ_[p]) *
        (ω (1, n.val, j) : ℚ_[p]) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro n hn
    exact ite_eq_left (hm.trans ((hr n.val).mp n.isLt))
  change (∑' n, thresholdSourceTerm p k ω i j n) + _ = _
  rw [← hs.sum_add_tsum_nat_add r, hfirst, add_assoc]

/-- At and above the threshold, the exact infinite remainder is integral. -/
theorem norm_thresholdRemainder_le_one (k : Delta) (m : ℤ)
    (hm : tailExponent k < (m : Exponent)) (r : ℕ)
    (hr : ∀ n : ℕ, n < r ↔ (m : Exponent) < k.val n)
    (ω : Noise p) (a : ℤ) (ha : m ≤ a) (i j : ℕ) :
    ‖thresholdRemainder p k ω r a i j‖ ≤ 1 := by
  have htail : tailExponent k ≤ (a : Exponent) :=
    hm.le.trans (WithBot.coe_le_coe.mpr ha)
  have hterm (n : ℕ) : ‖(p : ℚ_[p]) ^ a * thresholdSourceTerm p k ω i j (n + r)‖ ≤ 1 := by
    have hn : k.val (n + r) ≤ (a : Exponent) := by
      have hnm : k.val (n + r) ≤ (m : Exponent) :=
        le_of_not_gt (fun h => by have := (hr (n + r)).mpr h; omega)
      exact hnm.trans (WithBot.coe_le_coe.mpr ha)
    unfold thresholdSourceTerm
    split_ifs
    · rw [← mul_assoc, ← mul_assoc, norm_mul, norm_mul]
      have hcoef := norm_scaled_diagEntry_le_one_of_le p a (k.val (n + r)) hn
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (ω (1, n + r, j)).property).trans
          (mul_le_of_le_one_right (norm_nonneg _) (ω (0, n + r, i)).property) |>.trans hcoef
    · simp
  have hs : Summable (fun n : ℕ => (p : ℚ_[p]) ^ a * thresholdSourceTerm p k ω i j (n + r)) :=
    ((summable_nat_add_iff r).mpr (ergodicSeries_converges p k ω i j)).mul_left _
  unfold thresholdRemainder
  rw [mul_add, ← tsum_mul_left]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le
  · exact norm_tsum_le_one_of_forall _ hs hterm
  · rw [← mul_assoc, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ω (2, i, j)).property).trans
      (norm_scaled_diagEntry_le_one_of_le p a (tailExponent k) htail)

/-- The actual scaled square has a finite high-prefix signal and the exact remainder. -/
theorem corner_randomEntry_threshold_prefix (k : Delta) (m : ℤ)
    (hm : tailExponent k < (m : Exponent)) (r : ℕ)
    (hr : ∀ n : ℕ, n < r ↔ (m : Exponent) < k.val n) (ω : Noise p) (N : ℕ) (a : ℤ) :
    (p : ℚ_[p]) ^ a • corner p N (randomEntry p k ω) =
      (Matrix.of (fun (i : Fin N) (n : Fin r) => ω (0, n.val, i.val))).map
        PadicInt.Coe.ringHom *
      Matrix.diagonal (fun n : Fin r => (p : ℚ_[p]) ^ a * diagEntry p (k.val n.val)) *
      ((Matrix.of (fun (j : Fin N) (n : Fin r) => ω (1, n.val, j.val))).map
        PadicInt.Coe.ringHom).transpose +
      Matrix.of (fun i j : Fin N => thresholdRemainder p k ω r a i.val j.val) := by
  ext i j
  change (p : ℚ_[p]) ^ a * randomEntry p k ω i.val j.val = _
  rw [randomEntry_threshold_prefix p k m hm r hr ω i.val j.val, mul_add, Finset.mul_sum]
  simp only [Matrix.add_apply, Matrix.of_apply, thresholdRemainder]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply,
    PadicInt.Coe.ringHom_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- Restrict an arbitrary source spectrum to a finite initial segment. -/
def thresholdPrefixSpectrum (k : Delta) (r : ℕ) : DeltaN r :=
  ⟨fun j => k.val j.val, fun _i _j hij => k.property hij⟩

/-- Unit spatial frames recover every scaled energy at or above the chosen threshold. -/
theorem thresholdSpectrum_energy_eq_of_frames (k : Delta) (m : ℤ)
    (hm : tailExponent k < (m : Exponent)) (r : ℕ)
    (hr : ∀ n : ℕ, n < r ↔ (m : Exponent) < k.val n)
    (ω : Noise p) (N : ℕ) (f g : Fin r → Fin N)
    (hX : IsUnit (Matrix.of (fun u v : Fin r => ω (0, v.val, (f u).val))))
    (hY : IsUnit (Matrix.of (fun u v : Fin r => ω (1, v.val, (g u).val))))
    (a : ℤ) (ha : m ≤ a) :
    spectrumEnergy (singularNumbers p N (corner p N (randomEntry p k ω))) a =
      spectrumEnergy (thresholdPrefixSpectrum k r) a := by
  let X : Matrix (Fin N) (Fin r) ℤ_[p] := Matrix.of (fun i n => ω (0, n.val, i.val))
  let Y : Matrix (Fin N) (Fin r) ℤ_[p] := Matrix.of (fun j n => ω (1, n.val, j.val))
  let d : Fin r → ℚ_[p] := fun n => (p : ℚ_[p]) ^ a * diagEntry p (k.val n.val)
  let W : FinMat p N := Matrix.of (fun i j => thresholdRemainder p k ω r a i.val j.val)
  have hW : ∀ i j, ‖W i j‖ ≤ 1 :=
    fun i j => norm_thresholdRemainder_le_one p k m hm r hr ω a ha i.val j.val
  have hg := gamma_integral_frame_diagonal_add_integral p X Y f g hX hY d W hW
  have hZ : (p : ℚ_[p]) ^ a • corner p N (randomEntry p k ω) =
      X.map PadicInt.Coe.ringHom * Matrix.diagonal d *
        (Y.map PadicInt.Coe.ringHom).transpose + W :=
    corner_randomEntry_threshold_prefix p k m hm r hr ω N a
  rw [← hZ] at hg
  have hreal := congrArg (fun z : ℝ≥0 => (z : ℝ)) hg
  simp only [NNReal.coe_prod, NNReal.coe_max, NNReal.coe_one, coe_nnnorm, d,
    max_one_norm_scaled_diagEntry] at hreal
  rw [Finset.prod_pow_eq_pow_sum] at hreal
  have hsing := gamma_scaled_of_singularWitness p _ _
    (singularNumbers_spec p N (corner p N (randomEntry p k ω))) a
  apply (pow_right_strictMono₀ (prime_real_one_lt p)).injective
  exact hsing.symm.trans hreal

/-- The finite high prefix contains exactly r exponents above its defining threshold. -/
theorem thresholdPrefixSpectrum_tailCount (k : Delta) (m : ℤ) (r : ℕ)
    (hr : ∀ n : ℕ, n < r ↔ (m : Exponent) < k.val n) :
    spectrumTailCount (thresholdPrefixSpectrum k r) m = r := by
  unfold spectrumTailCount
  have hf : Finset.univ.filter (fun j : Fin r => (m : Exponent) <
      (thresholdPrefixSpectrum k r).val j) = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro j hj
    exact (hr j.val).mp j.isLt
  rw [hf, Finset.card_fin]

/-- The natural-index set of source coordinates above the threshold is finite,
and its literal set cardinality is the finite prefix length. -/
theorem ncard_spectrum_threshold (k : Delta) (m : ℤ) (r : ℕ)
    (hr : ∀ n : ℕ, n < r ↔ (m : Exponent) < k.val n) :
    ({n : ℕ | (m : Exponent) < k.val n} : Set ℕ).ncard = r := by
  have hs : {n : ℕ | (m : Exponent) < k.val n} = (Finset.range r : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
    exact (hr n).symm
  rw [hs, Set.ncard_coe_finset, Finset.card_range]

/-- There are only finitely many source coordinates above an integer threshold
strictly larger than the source tail, including a minus-infinity tail. -/
theorem finite_spectrum_threshold (k : Delta) (m : ℤ)
    (hm : tailExponent k < (m : Exponent)) :
    ({n : ℕ | (m : Exponent) < k.val n} : Set ℕ).Finite := by
  obtain ⟨r, hr⟩ := exists_spectrum_threshold_prefix k m hm
  apply (Finset.finite_toSet (Finset.range r)).subset
  intro n hn
  exact Finset.mem_range.mpr ((hr n).mpr hn)

/-- Above the source tail, actual corner singular counts eventually recover the
finite number of source coordinates strictly above the chosen integer threshold. -/
theorem ae_eventually_spectrumTailCount_eq_threshold (k : Delta) (m : ℤ)
    (hm : tailExponent k < (m : Exponent)) :
    ∀ᵐ ω ∂noiseLaw p, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      spectrumTailCount (singularNumbers p N (corner p N (randomEntry p k ω))) m =
        ({n : ℕ | (m : Exponent) < k.val n} : Set ℕ).ncard := by
  obtain ⟨r, hr⟩ := exists_spectrum_threshold_prefix k m hm
  filter_upwards [ae_eventually_unit_XY_frames p r] with ω hω
  obtain ⟨N0, hω⟩ := hω
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := hω N hN
  have h0 := thresholdSpectrum_energy_eq_of_frames p k m hm r hr ω N f g hf hg m le_rfl
  have h1 := thresholdSpectrum_energy_eq_of_frames p k m hm r hr ω N f g hf hg (m + 1) (by omega)
  have hactual := spectrumEnergy_succ (singularNumbers p N (corner p N (randomEntry p k ω))) m
  have hprefix := spectrumEnergy_succ (thresholdPrefixSpectrum k r) m
  rw [thresholdPrefixSpectrum_tailCount k m r hr] at hprefix
  rw [ncard_spectrum_threshold k m r hr]
  omega

/-- The threshold recovery statements hold simultaneously for all admissible
integer thresholds; each threshold has its own eventual corner bound. -/
theorem ae_all_eventually_spectrumTailCount_eq_threshold (k : Delta) :
    ∀ᵐ ω ∂noiseLaw p, ∀ m : ℤ, tailExponent k < (m : Exponent) →
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        spectrumTailCount (singularNumbers p N (corner p N (randomEntry p k ω))) m =
          ({n : ℕ | (m : Exponent) < k.val n} : Set ℕ).ncard := by
  apply ae_all_iff.mpr
  intro m
  by_cases hm : tailExponent k < (m : Exponent)
  · exact (ae_eventually_spectrumTailCount_eq_threshold p k m hm).mono (fun _ h _ => h)
  · exact Eventually.of_forall (fun _ h => False.elim (hm h))

end PadicHua
