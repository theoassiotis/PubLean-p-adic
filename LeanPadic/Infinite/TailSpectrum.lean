module

public import LeanPadic.Infinite.HaarFrames
public import LeanPadic.Infinite.ProductZeroOne
public import LeanPadic.Singular.Interlacing

/-! Arbitrarily many singular directions at a finite source tail. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical BigOperators NNReal
namespace PadicHua

/-- A finite source tail is attained permanently, by discreteness of integer exponents. -/
theorem eventually_spectrum_eq_finite_tail (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) : ∃ r : ℕ, ∀ n : ℕ, r ≤ n → k.val n = (c : Exponent) := by
  have ht := tailExponent_isLimit k
  rw [hc, WithBot.nhds_coe, nhds_discrete, Filter.map_pure] at ht
  exact eventually_atTop.mp (Filter.tendsto_pure.mp ht)

variable (p : ℕ) [Fact p.Prime]

/-- With a finite tail, every entry of the source map is a finite
polynomial in the noise coordinates, hence continuous. -/
theorem continuous_randomEntry_of_finite_tail (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) : Continuous (randomEntry p k) := by
  obtain ⟨r, hr⟩ := eventually_spectrum_eq_finite_tail k c hc
  have hentry (ω : Noise p) (i j : ℕ) : randomEntry p k ω i j =
      (∑ n ∈ Finset.range r, if tailExponent k < k.val n then
        diagEntry p (k.val n) * (ω (0, n, i) : ℚ_[p]) * (ω (1, n, j) : ℚ_[p]) else 0) +
        diagEntry p (tailExponent k) * (ω (2, i, j) : ℚ_[p]) := by
    unfold randomEntry
    congr 1
    apply tsum_eq_sum
    intro n hn
    rw [hr n (by simpa using hn), hc]
    simp
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have heq : (fun ω : Noise p => randomEntry p k ω i j) =
      fun ω : Noise p => (∑ n ∈ Finset.range r, if tailExponent k < k.val n then
        diagEntry p (k.val n) * (ω (0, n, i) : ℚ_[p]) * (ω (1, n, j) : ℚ_[p]) else 0) +
        diagEntry p (tailExponent k) * (ω (2, i, j) : ℚ_[p]) := funext (fun ω => hentry ω i j)
  rw [heq]
  apply Continuous.add
  · apply continuous_finsetSum
    intro n hn
    split_ifs <;> fun_prop
  · fun_prop

/-- A p-adic square sufficiently close entrywise to identity is an integral unit. -/
theorem exists_integral_unit_of_near_identity {L : ℕ} (A : FinMat p L)
    (hA : ∀ i j, ‖A i j - (1 : FinMat p L) i j‖ < 1) :
    ∃ B : IntegralGL p L, rationalMatrix p B = A := by
  have hnorm (i j : Fin L) : ‖A i j‖ ≤ 1 := by
    calc
      _ = ‖(A i j - (1 : FinMat p L) i j) + (1 : FinMat p L) i j‖ := by simp
      _ ≤ max ‖A i j - (1 : FinMat p L) i j‖ ‖(1 : FinMat p L) i j‖ :=
        IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (hA i j).le (by by_cases h : i = j <;> simp [Matrix.one_apply, h])
  let U : Matrix (Fin L) (Fin L) ℤ_[p] := fun i j => ⟨A i j, hnorm i j⟩
  have hred : PadicInt.toZMod.mapMatrix U = 1 := by
    ext i j
    have hclose : ‖U i j - (1 : Matrix (Fin L) (Fin L) ℤ_[p]) i j‖ < 1 := by
      rw [← PadicInt.norm_coe, PadicInt.coe_sub]
      by_cases hij : i = j <;> simpa [U, Matrix.one_apply, hij] using hA i j
    have h := (toZMod_eq_iff_norm_sub_lt_one p (U i j)
      ((1 : Matrix (Fin L) (Fin L) ℤ_[p]) i j)).mpr hclose
    change PadicInt.toZMod (U i j) = (if i = j then 1 else 0)
    simpa only [Matrix.one_apply, apply_ite, map_one, map_zero] using h
  obtain ⟨B, hB⟩ := isUnit_matrix_of_toZMod_eq_one p U hred
  refine ⟨B, ?_⟩
  ext i j
  change (B.val i j : ℚ_[p]) = A i j
  rw [hB]

/-- A square whose p^c-normalization is near identity has all singular exponents c. -/
theorem spectrumTailCount_eq_dim_of_scaled_near_identity {L : ℕ} (Z : FinMat p L) (c : ℤ)
    (hZ : ∀ i j, ‖(p : ℚ_[p]) ^ c * Z i j - (1 : FinMat p L) i j‖ < 1) :
    spectrumTailCount (singularNumbers p L Z) (c - 1) = L := by
  obtain ⟨B, hB⟩ := exists_integral_unit_of_near_identity p ((p : ℚ_[p]) ^ c • Z) hZ
  let κ : DeltaN L := ⟨fun _ => (c : Exponent), fun _ _ _ => le_rfl⟩
  have hw : singularWitness p Z κ := by
    refine ⟨B, 1, ?_⟩
    rw [rationalMatrix_one, Matrix.mul_one]
    ext i j
    rw [Matrix.mul_diagonal]
    have hBij := congrArg (fun M : FinMat p L => M i j) hB
    rw [hBij]
    change Z i j = ((p : ℚ_[p]) ^ c * Z i j) * (p : ℚ_[p]) ^ (-c)
    have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [zpow_neg]
    field_simp
  rw [singularNumbers_eq_of_witness p Z κ hw]
  unfold spectrumTailCount
  have hlt : ((c - 1 : ℤ) : Exponent) < (c : Exponent) := WithBot.coe_lt_coe.mpr (by omega)
  simp [κ, hlt]

/-- Some spatial L-by-L minor becomes entrywise close to identity after tail normalization. -/
def tailUnitMinorEvent (k : Delta) (c : ℤ) (L : ℕ) : Set (Noise p) :=
  {ω | ∃ f g : Fin L → ℕ, ∀ i j : Fin L,
    ‖(p : ℚ_[p]) ^ c * randomEntry p k ω (f i) (g j) -
      (if i = j then 1 else 0 : ℚ_[p])‖ < 1}

theorem isOpen_tailUnitMinorEvent (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) (L : ℕ) :
    IsOpen (tailUnitMinorEvent p k c L) := by
  unfold tailUnitMinorEvent
  simp only [Set.ofPred_exists, Set.ofPred_forall]
  apply isOpen_iUnion
  intro f
  apply isOpen_iUnion
  intro g
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  have hentry : Continuous (fun ω : Noise p => randomEntry p k ω (f i) (g j)) :=
    (continuous_apply _).comp ((continuous_apply _).comp
      (continuous_randomEntry_of_finite_tail p k c hc))
  exact isOpen_lt ((continuous_const.mul hentry).sub continuous_const).norm continuous_const

/-- An explicit zero-signal identity-noise realization lies in the event. -/
theorem tailUnitMinorEvent_nonempty (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) (L : ℕ) :
    (tailUnitMinorEvent p k c L).Nonempty := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨(fun z => if z.1 = 2 then if z.2.1 = z.2.2 then 1 else 0 else 0),
    Fin.val, Fin.val, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simp [randomEntry, hc, diagEntry, zpow_neg, zpow_ne_zero c hp]
  · have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [randomEntry, hc, diagEntry, hij, hij']

theorem tailUnitMinorEvent_blockSwap (k : Delta) (c : ℤ) (L M : ℕ) :
    (blockSwapNoise p M) ⁻¹' tailUnitMinorEvent p k c L = tailUnitMinorEvent p k c L := by
  ext ω
  simp only [tailUnitMinorEvent, Set.mem_preimage, Set.mem_ofPred_eq, randomEntry_blockSwapNoise]
  constructor
  · rintro ⟨f, g, h⟩
    exact ⟨fun i => blockSwapNat M (f i), fun j => blockSwapNat M (g j), h⟩
  · rintro ⟨f, g, h⟩
    refine ⟨fun i => blockSwapNat M (f i), fun j => blockSwapNat M (g j), ?_⟩
    intro i j
    rw [blockSwapNat_involutive M (f i), blockSwapNat_involutive M (g j)]
    exact h i j

/-- Every prescribed minor size occurs somewhere after normalization by a finite source tail. -/
theorem ae_tailUnitMinorEvent (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) (L : ℕ) :
    ∀ᵐ ω ∂noiseLaw p, ω ∈ tailUnitMinorEvent p k c L := by
  have hpos : 0 < noiseLaw p (tailUnitMinorEvent p k c L) :=
    (isOpen_tailUnitMinorEvent p k c hc L).measure_pos (noiseLaw p)
      (tailUnitMinorEvent_nonempty p k c hc L)
  have hzeroone := infinitePi_zero_one_of_displacing_permutations (integerHaar p)
    (isOpen_tailUnitMinorEvent p k c hc L).measurableSet (fun F => by
      obtain ⟨M, hM⟩ := exists_blockSwapNoiseIndex_disjoint F
      exact ⟨blockSwapNoiseIndex M, hM, noiseLaw_measurePreserving_blockSwapNoise p M,
        tailUnitMinorEvent_blockSwap p k c L M⟩)
  have hone : noiseLaw p (tailUnitMinorEvent p k c L) = 1 := by
    cases hzeroone with
    | inl hzero => exact False.elim (hpos.ne' hzero)
    | inr hone => exact hone
  rw [ae_iff]
  change noiseLaw p (tailUnitMinorEvent p k c L)ᶜ = 0
  rw [measure_compl (isOpen_tailUnitMinorEvent p k c hc L).measurableSet (by finiteness), hone]
  simp

/-- A normalized unit minor supplies the requested number of corner singular
directions at the finite tail, and stays visible in every larger initial square. -/
theorem eventually_spectrumTailCount_ge_of_tailUnitMinorEvent (k : Delta) (c : ℤ) (L : ℕ)
    (ω : Noise p) (hω : ω ∈ tailUnitMinorEvent p k c L) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      L ≤ spectrumTailCount (singularNumbers p N (corner p N (randomEntry p k ω))) (c - 1) := by
  obtain ⟨f, g, h⟩ := hω
  let N0 := max (Finset.univ.sup f) (Finset.univ.sup g) + 1
  refine ⟨N0, fun N hN => ?_⟩
  have hltF (i : Fin L) : f i < N := by
    have hf := Finset.le_sup (f := f) (Finset.mem_univ i)
    dsimp [N0] at hN
    omega
  have hltG (j : Fin L) : g j < N := by
    have hg := Finset.le_sup (f := g) (Finset.mem_univ j)
    dsimp [N0] at hN
    omega
  let fN : Fin L → Fin N := fun i => ⟨f i, hltF i⟩
  let gN : Fin L → Fin N := fun j => ⟨g j, hltG j⟩
  have hminor : spectrumTailCount (singularNumbers p L
      ((corner p N (randomEntry p k ω)).submatrix fN gN)) (c - 1) = L :=
    spectrumTailCount_eq_dim_of_scaled_near_identity p _ c (fun i j => h i j)
  have hle := spectrumTailCount_submatrix_le p (corner p N (randomEntry p k ω)) fN gN (c - 1)
  rwa [hminor] at hle

/-- At a finite source tail c, every fixed number of singular directions is
present in all sufficiently large actual corners at threshold c-1, almost surely. -/
theorem ae_eventually_spectrumTailCount_ge_finite_tail (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) (L : ℕ) :
    ∀ᵐ ω ∂noiseLaw p, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      L ≤ spectrumTailCount (singularNumbers p N (corner p N (randomEntry p k ω))) (c - 1) := by
  filter_upwards [ae_tailUnitMinorEvent p k c hc L] with ω hω
  exact eventually_spectrumTailCount_ge_of_tailUnitMinorEvent p k c L ω hω

/-- Simultaneously for every L, the actual corners have at least L singular
directions at a finite source tail, with a threshold depending on L. -/
theorem ae_all_eventually_spectrumTailCount_ge_finite_tail (k : Delta) (c : ℤ)
    (hc : tailExponent k = (c : Exponent)) :
    ∀ᵐ ω ∂noiseLaw p, ∀ L : ℕ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      L ≤ spectrumTailCount (singularNumbers p N (corner p N (randomEntry p k ω))) (c - 1) := by
  exact ae_all_iff.mpr (fun L => ae_eventually_spectrumTailCount_ge_finite_tail p k c hc L)

end PadicHua
