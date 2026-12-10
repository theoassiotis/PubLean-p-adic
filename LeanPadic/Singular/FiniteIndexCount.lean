module

public import LeanPadic.Singular.StabilizerCount
public import LeanPadic.Singular.ParabolicCount
public import LeanPadic.Singular.ResidueBlocks

/-! Finite combinatorial identities for the stabilizer lifting count.
These do not assume the remaining invertible lifting cardinality. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace PadicHua

/-- The number of strict off-block positions, expressed as a literal double sum. -/
theorem card_strictSpectrumPosition_eq_sum {N : ℕ} (k : IntegerSpectrum N) :
    Nat.card (StrictSpectrumPosition k) =
      ∑ i : Fin N, ∑ j : Fin N, if k.val j < k.val i then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  exact Fintype.sum_prod_type (fun ij : Fin N × Fin N => if k.val ij.2 < k.val ij.1 then 1 else 0)

/-- Equality positions are exactly pairs within one multiplicity block. -/
theorem sum_equalSpectrumPositions {N : ℕ} (k : IntegerSpectrum N) :
    (∑ i : Fin N, ∑ j : Fin N, if k.val i = k.val j then 1 else 0) =
      ∑ v ∈ Finset.univ.image k.val, finiteMultiplicity k v ^ 2 := by
  have hrow (i : Fin N) : (∑ j : Fin N, if k.val i = k.val j then 1 else 0) =
      finiteMultiplicity k (k.val i) := by
    simp only [finiteMultiplicity, Finset.card_filter, eq_comm]
  simp_rw [hrow]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ.image k.val) (g := k.val)
    (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩) (fun i => finiteMultiplicity k (k.val i))]
  apply Finset.sum_congr rfl
  intro v hv
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin N => k.val i = v), finiteMultiplicity k v := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := by simp [finiteMultiplicity, pow_two]

/-- All matrix positions partition into strict positions in either orientation
and equal-exponent blocks. -/
theorem spectrum_position_count {N : ℕ} (k : IntegerSpectrum N) :
    N * N = 2 * Nat.card (StrictSpectrumPosition k) +
      ∑ v ∈ Finset.univ.image k.val, finiteMultiplicity k v ^ 2 := by
  have hpoint (i j : Fin N) : (1 : ℕ) =
      (if k.val j < k.val i then 1 else 0) +
      (if k.val i = k.val j then 1 else 0) +
      (if k.val i < k.val j then 1 else 0) := by
    rcases lt_trichotomy (k.val i) (k.val j) with h | h | h
    · simp [h, not_lt_of_ge h.le, ne_of_lt h]
    · simp [h]
    · simp [h, not_lt_of_ge h.le, ne_of_gt h]
  have hswap : (∑ i : Fin N, ∑ j : Fin N, if k.val i < k.val j then 1 else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if k.val j < k.val i then 1 else 0 := by
    exact Finset.sum_comm
  have hsum := congrArg (fun f : Fin N → Fin N → ℕ => ∑ i : Fin N, ∑ j : Fin N, f i j)
    (funext (fun i => funext (hpoint i)))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_add_distrib] at hsum
  rw [hswap] at hsum
  simp only [← card_strictSpectrumPosition_eq_sum, sum_equalSpectrumPositions] at hsum
  norm_cast at hsum
  omega

/-- Raising zero entry-depths to one adds exactly all allowed residue positions. -/
theorem sum_max_one_stabilizerDepth {N : ℕ} (k : IntegerSpectrum N) :
    (∑ i : Fin N, ∑ j : Fin N, max 1 (stabilizerEntryDepth k i j)) =
      (∑ i : Fin N, ∑ j : Fin N, stabilizerEntryDepth k i j) +
        Nat.card (StrictSpectrumPosition k) +
          ∑ v ∈ Finset.univ.image k.val, finiteMultiplicity k v ^ 2 := by
  have hpoint (i j : Fin N) : max 1 (stabilizerEntryDepth k i j) =
      stabilizerEntryDepth k i j + (if k.val j < k.val i then 1 else 0) +
        (if k.val i = k.val j then 1 else 0) := by
    unfold stabilizerEntryDepth
    rcases lt_trichotomy (k.val i) (k.val j) with h | h | h
    · simp only [not_lt_of_ge h.le, ne_of_lt h, ite_false, add_zero]
      apply max_eq_right
      omega
    · simp [h]
    · have hd : (k.val j - k.val i).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      simp [hd, h, ne_of_gt h]
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [← card_strictSpectrumPosition_eq_sum, sum_equalSpectrumPositions]

/-- Constrained matrix units are the same actual matrices with unit property. -/
def constrainedUnitsEquiv (p N M : ℕ) [Fact p.Prime] (d : Fin N → Fin N → ℕ) :
    {A : (Matrix (Fin N) (Fin N) (ZMod (p ^ M)))ˣ //
      ∀ i j, A.val i j ∈ residueDivisibilitySubgroup p M (d i j)} ≃
    {A : constrainedResidueAddSubgroup p N M d // IsUnit A.val} where
  toFun A := ⟨⟨A.val.val, A.property⟩, A.val.isUnit⟩
  invFun A := ⟨A.property.unit, by
    have h : A.property.unit.val = A.val.val := A.property.unit_spec
    rw [h]
    exact A.val.property⟩
  left_inv A := by
    apply Subtype.ext
    exact Units.ext (IsUnit.unit_spec A.val.isUnit)
  right_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    exact IsUnit.unit_spec A.property

/-- The exact invertible lifting count over every positive precision. -/
theorem card_constrainedResidueUnits (p N M : ℕ) [Fact p.Prime] (hM : M ≠ 0)
    (d : Fin N → Fin N → ℕ) (hd : ∀ i j, d i j ≤ M) :
    Nat.card {A : (Matrix (Fin N) (Fin N) (ZMod (p ^ M)))ˣ //
      ∀ i j, A.val i j ∈ residueDivisibilitySubgroup p M (d i j)} =
      Nat.card {A : depthPatternAddSubgroup p N d // IsUnit A.val} *
        p ^ (∑ i : Fin N, ∑ j : Fin N, (M - max 1 (d i j))) := by
  let f := constrainedResidueReductionHom p N M hM d
  let S : Set (depthPatternAddSubgroup p N d) := {A | IsUnit A.val}
  rw [Nat.card_congr (constrainedUnitsEquiv p N M d)]
  have e : {A : constrainedResidueAddSubgroup p N M d // IsUnit A.val} ≃
      {A : constrainedResidueAddSubgroup p N M d // f A ∈ S} :=
    Equiv.subtypeEquivRight (fun A => (primePowerResidueHom_matrix_isUnit_iff p N M hM A.val).symm)
  rw [Nat.card_congr e, card_preimage_addHom f (constrainedResidueReductionHom_surjective p N M hM d) S,
    card_constrainedResidueReductionHom_ker p N M hM d hd]
  rfl

/-- The field unit subset in the actual depth pattern is exactly the parabolic ensemble. -/
def depthPatternUnitsEquivParabolic (p : ℕ) [Fact p.Prime] {N : ℕ} (k : IntegerSpectrum N) :
    {A : depthPatternAddSubgroup p N (stabilizerEntryDepth k) // IsUnit A.val} ≃
    {A : Matrix (Fin N) (Fin N) (ZMod p) //
      A.BlockTriangular (fun i => OrderDual.toDual (k.val i)) ∧ IsUnit A} where
  toFun A := ⟨A.val.val, (mem_depthPattern_iff_blockTriangular p k _).mp A.val.property, A.property⟩
  invFun A := ⟨⟨A.val, (mem_depthPattern_iff_blockTriangular p k _).mpr A.property.1⟩, A.property.2⟩
  left_inv _A := rfl
  right_inv _A := rfl

/-- The actual finite stabilizer image count, before simplifying its exponent. -/
theorem card_spectrumConstrainedUnits (p : ℕ) [Fact p.Prime] {N : ℕ}
    (k : IntegerSpectrum N) (M : ℕ) (hM : M ≠ 0)
    (hd : ∀ i j, stabilizerEntryDepth k i j ≤ M) :
    Nat.card {A : (Matrix (Fin N) (Fin N) (ZMod (p ^ M)))ˣ //
      ∀ i j, A.val i j ∈ residueDivisibilitySubgroup p M (stabilizerEntryDepth k i j)} =
      p ^ ((∑ i : Fin N, ∑ j : Fin N, (M - max 1 (stabilizerEntryDepth k i j))) +
        Nat.card (StrictSpectrumPosition k)) *
      ∏ v ∈ Finset.univ.image k.val,
        Nat.card (Matrix {i : Fin N // k.val i = v} {i : Fin N // k.val i = v} (ZMod p))ˣ := by
  rw [card_constrainedResidueUnits p N M hM _ hd,
    Nat.card_congr (depthPatternUnitsEquivParabolic p k), card_parabolicMatrix, pow_add]
  ring

/-- Conservation of all scalar lifting exponents, in subtraction-free form. -/
theorem spectrum_lifting_exponent_balance {N : ℕ} (k : IntegerSpectrum N)
    (M : ℕ) (hM : M ≠ 0) (hd : ∀ i j, stabilizerEntryDepth k i j ≤ M) :
    (∑ i : Fin N, ∑ j : Fin N, (M - max 1 (stabilizerEntryDepth k i j))) +
      Nat.card (StrictSpectrumPosition k) +
      (∑ v ∈ Finset.univ.image k.val, finiteMultiplicity k v ^ 2) +
      (∑ i : Fin N, ∑ j : Fin N, stabilizerEntryDepth k i j) = M * (N * N) := by
  have htotal : (∑ i : Fin N, ∑ j : Fin N, (M - max 1 (stabilizerEntryDepth k i j))) +
      (∑ i : Fin N, ∑ j : Fin N, max 1 (stabilizerEntryDepth k i j)) = M * (N * N) := by
    calc
      _ = ∑ i : Fin N, ∑ j : Fin N,
          ((M - max 1 (stabilizerEntryDepth k i j)) + max 1 (stabilizerEntryDepth k i j)) := by
        simp only [Finset.sum_add_distrib]
      _ = ∑ _i : Fin N, ∑ _j : Fin N, M := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        exact Nat.sub_add_cancel (max_le (Nat.pos_of_ne_zero hM) (hd i j))
      _ = _ := by simp; ring
  rw [sum_max_one_stabilizerDepth] at htotal
  omega

/-- The product of actual equal-block GL cardinals has the 
q-Pochhammer normalization, without replacing blocks by an unproved count. -/
theorem normalized_spectrumBlock_product (p : ℕ) [Fact p.Prime] {N : ℕ}
    (k : IntegerSpectrum N) :
    (∏ v ∈ Finset.univ.image k.val,
      (Nat.card (Matrix {i : Fin N // k.val i = v} {i : Fin N // k.val i = v} (ZMod p))ˣ : ℝ)) *
      ((p : ℝ)⁻¹) ^ (∑ v ∈ Finset.univ.image k.val, finiteMultiplicity k v ^ 2) =
        ∏ v ∈ Finset.univ.image k.val, qPochhammer (q p) (q p) (finiteMultiplicity k v) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v hv
  simpa only [pow_two] using normalized_card_spectrumBlockUnits p k v

/-- The exact normalized finite-precision stabilizer count, with all entry-depth
and equal-block factors evaluated. -/
theorem normalized_spectrumConstrainedUnits (p : ℕ) [Fact p.Prime] {N : ℕ}
    (k : IntegerSpectrum N) (M : ℕ) (hM : M ≠ 0)
    (hd : ∀ i j, stabilizerEntryDepth k i j ≤ M) :
    (Nat.card {A : (Matrix (Fin N) (Fin N) (ZMod (p ^ M)))ˣ //
      ∀ i j, A.val i j ∈ residueDivisibilitySubgroup p M (stabilizerEntryDepth k i j)} : ℝ) *
        ((p : ℝ)⁻¹) ^ (M * (N * N)) =
      ((p : ℝ)⁻¹) ^ (∑ i : Fin N, ∑ j : Fin N, stabilizerEntryDepth k i j) *
        ∏ v ∈ Finset.univ.image k.val, qPochhammer (q p) (q p) (finiteMultiplicity k v) := by
  let E := (∑ i : Fin N, ∑ j : Fin N, (M - max 1 (stabilizerEntryDepth k i j))) +
    Nat.card (StrictSpectrumPosition k)
  let B := ∑ v ∈ Finset.univ.image k.val, finiteMultiplicity k v ^ 2
  let D := ∑ i : Fin N, ∑ j : Fin N, stabilizerEntryDepth k i j
  have hbal : E + B + D = M * (N * N) := spectrum_lifting_exponent_balance k M hM hd
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : (p : ℝ) ^ E * ((p : ℝ)⁻¹) ^ E = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp, one_pow]
  rw [card_spectrumConstrainedUnits p k M hM hd]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  change (p : ℝ) ^ E * (∏ v ∈ Finset.univ.image k.val,
    (Nat.card (Matrix {i : Fin N // k.val i = v} {i : Fin N // k.val i = v} (ZMod p))ˣ : ℝ)) *
      ((p : ℝ)⁻¹) ^ (M * (N * N)) = _
  rw [← hbal, pow_add, pow_add]
  calc
    _ = ((p : ℝ) ^ E * ((p : ℝ)⁻¹) ^ E) *
      (((∏ v ∈ Finset.univ.image k.val,
        (Nat.card (Matrix {i : Fin N // k.val i = v} {i : Fin N // k.val i = v} (ZMod p))ˣ : ℝ)) *
          ((p : ℝ)⁻¹) ^ B) * ((p : ℝ)⁻¹) ^ D) := by ring
    _ = _ := by rw [hc, one_mul, normalized_spectrumBlock_product]; ring

/-- The normalized cardinal of GL over every positive prime-power precision. -/
theorem normalized_card_GL_primePower (p N M : ℕ) [Fact p.Prime] (hM : M ≠ 0) :
    (Nat.card (Matrix (Fin N) (Fin N) (ZMod (p ^ M)))ˣ : ℝ) *
      ((p : ℝ)⁻¹) ^ (M * (N * N)) = qPochhammer (q p) (q p) N := by
  let k : IntegerSpectrum N := ⟨fun _ => 0, antitone_const⟩
  have hd (i j : Fin N) : stabilizerEntryDepth k i j = 0 := by simp [stabilizerEntryDepth, k]
  let e : {A : (Matrix (Fin N) (Fin N) (ZMod (p ^ M)))ˣ //
      ∀ i j, A.val i j ∈ residueDivisibilitySubgroup p M (stabilizerEntryDepth k i j)} ≃
      (Matrix (Fin N) (Fin N) (ZMod (p ^ M)))ˣ :=
    { toFun := Subtype.val
      invFun := fun A => ⟨A, fun i j => by
        rw [hd]
        apply (mem_residueDivisibilitySubgroup_iff p M 0 _).mpr
        exact ⟨A.val i j, by simp⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := normalized_spectrumConstrainedUnits p k M hM (fun i j => by rw [hd]; exact Nat.zero_le M)
  rw [Nat.card_congr e] at h
  simp only [hd, Finset.sum_const_zero, pow_zero, one_mul] at h
  have hprod : (∏ v ∈ Finset.univ.image k.val, qPochhammer (q p) (q p) (finiteMultiplicity k v)) =
      qPochhammer (q p) (q p) N := by
    cases N with
    | zero => simp [k, qPochhammer]
    | succ N =>
      have hi : Finset.univ.image k.val = {0} := by
        ext v
        constructor
        · rintro hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_singleton.mpr rfl
        · intro hv
          have hv0 : v = 0 := Finset.mem_singleton.mp hv
          subst v
          exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      rw [hi, Finset.prod_singleton]
      simp [finiteMultiplicity, k]
  rwa [hprod] at h

/-- The numerical real stabilizer index at every nonzero spectrum precision. -/
theorem diagonalStabilizer_index_real_of_precision_ne_zero (p : ℕ) [Fact p.Prime] {N : ℕ}
    (k : IntegerSpectrum N) (hM : spectrumPrecision k ≠ 0) :
    ((integralConjugationStabilizer p (singularDiagonalUnit p k)).index : ℝ) =
      (p : ℝ) ^ (∑ i : Fin N, ∑ j : Fin N, stabilizerEntryDepth k i j) *
        qPochhammer (q p) (q p) N /
          ∏ v ∈ Finset.univ.image k.val, qPochhammer (q p) (q p) (finiteMultiplicity k v) := by
  let H := integralConjugationStabilizer p (singularDiagonalUnit p k)
  let f := integralGLReductionHom p N (spectrumPrecision k)
  let J := H.map f
  let D := ∑ i : Fin N, ∑ j : Fin N, stabilizerEntryDepth k i j
  let P := ∏ v ∈ Finset.univ.image k.val, qPochhammer (q p) (q p) (finiteMultiplicity k v)
  let t := ((p : ℝ)⁻¹) ^ (spectrumPrecision k * (N * N))
  have hidx : H.index = J.index := by
    exact (H.index_map_eq (integralGLReductionHom_surjective p N _)
      (reduction_ker_le_diagonalConjugationStabilizer p k _ (sub_le_spectrumPrecision k))).symm
  have hnat : H.index * Nat.card J = Nat.card (Matrix (Fin N) (Fin N) (ZMod (p ^ spectrumPrecision k)))ˣ := by
    rw [hidx]
    exact J.index_mul_card
  have hr : (H.index : ℝ) * (Nat.card J : ℝ) =
      (Nat.card (Matrix (Fin N) (Fin N) (ZMod (p ^ spectrumPrecision k)))ˣ : ℝ) := by exact_mod_cast hnat
  have hH : (Nat.card J : ℝ) * t = ((p : ℝ)⁻¹) ^ D * P := by
    change (Nat.card ((integralConjugationStabilizer p (singularDiagonalUnit p k)).map
      (integralGLReductionHom p N (spectrumPrecision k))) : ℝ) * t = _
    rw [reduction_stabilizer_image_card]
    exact normalized_spectrumConstrainedUnits p k _ hM (stabilizerEntryDepth_le_precision k)
  have hG := normalized_card_GL_primePower p N (spectrumPrecision k) hM
  have hscaled : (H.index : ℝ) * (((p : ℝ)⁻¹) ^ D * P) = qPochhammer (q p) (q p) N := by
    rw [← hH, ← mul_assoc, hr]
    exact hG
  have hP : P ≠ 0 := (Finset.prod_pos (fun v hv => q_pochhammer_pos p _)).ne'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hcancel : ((p : ℝ)⁻¹) ^ D * (p : ℝ) ^ D = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hp, one_pow]
  apply (eq_div_iff hP).mpr
  calc
    _ = ((H.index : ℝ) * P) * (((p : ℝ)⁻¹) ^ D * (p : ℝ) ^ D) := by rw [hcancel, mul_one]
    _ = ((H.index : ℝ) * (((p : ℝ)⁻¹) ^ D * P)) * (p : ℝ) ^ D := by ring
    _ = _ := by rw [hscaled]; ring

/-- The numerical stabilizer index in every dimension and for every integer spectrum. -/
theorem diagonalStabilizer_index_real (p : ℕ) [Fact p.Prime] {N : ℕ}
    (k : IntegerSpectrum N) :
    ((integralConjugationStabilizer p (singularDiagonalUnit p k)).index : ℝ) =
      (p : ℝ) ^ (∑ i : Fin N, ∑ j : Fin N, stabilizerEntryDepth k i j) *
        qPochhammer (q p) (q p) N /
          ∏ v ∈ Finset.univ.image k.val, qPochhammer (q p) (q p) (finiteMultiplicity k v) := by
  by_cases hM : spectrumPrecision k ≠ 0
  · exact diagonalStabilizer_index_real_of_precision_ne_zero p k hM
  · have hM0 : spectrumPrecision k = 0 := not_ne_iff.mp hM
    have hconst : ∀ i j, k.val i = k.val j := by
      intro i j
      have h1 := sub_le_spectrumPrecision k i j
      have h2 := sub_le_spectrumPrecision k j i
      rw [hM0] at h1 h2
      omega
    have hD : (∑ i : Fin N, ∑ j : Fin N, stabilizerEntryDepth k i j) = 0 := by
      have hdij (i j : Fin N) : stabilizerEntryDepth k i j = 0 := by
        unfold stabilizerEntryDepth
        rw [hconst i j, sub_self, Int.toNat_zero]
      simp only [hdij, Finset.sum_const_zero]
    rw [diagonalStabilizer_index_one_of_constant p k hconst, hD, pow_zero, one_mul]
    have hP : (∏ v ∈ Finset.univ.image k.val, qPochhammer (q p) (q p) (finiteMultiplicity k v)) =
        qPochhammer (q p) (q p) N := by
      cases N with
      | zero => simp [qPochhammer]
      | succ N =>
        have hi : Finset.univ.image k.val = {k.val 0} := by
          ext v
          constructor
          · intro hv
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_singleton.mpr (hconst i 0)
          · intro hv
            have hv0 : v = k.val 0 := Finset.mem_singleton.mp hv
            subst v
            exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        have hm : finiteMultiplicity k (k.val 0) = N + 1 := by
          unfold finiteMultiplicity
          have hf : Finset.univ.filter (fun i : Fin (N + 1) => k.val i = k.val 0) = Finset.univ :=
            Finset.filter_eq_self.mpr (fun i hi => hconst i 0)
          rw [hf]
          simp
        rw [hi, Finset.prod_singleton, hm]
    rw [hP, div_self (q_pochhammer_pos p N).ne']
    norm_num

end PadicHua
