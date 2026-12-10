module

public import LeanPadic.Singular.DoubleCoset
public import LeanPadic.Singular.ReductionSurjectivity
public import Mathlib.Data.ZMod.QuotientGroup

/-! Finite-precision scalar and entrywise counts for the integral conjugation
stabilizer in Proposition 3.1. The final invertible-matrix stabilizer count is
a separate calculation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Residues divisible by p^d in precision p^M, as an actual additive subgroup. -/
def residueDivisibilitySubgroup (M d : ℕ) : AddSubgroup (ZMod (p ^ M)) :=
  AddSubgroup.zmultiples ((p ^ d : ℕ) : ZMod (p ^ M))

/-- The scalar divisibility subgroup has exactly p^(M-d) elements. -/
theorem card_residueDivisibilitySubgroup (M d : ℕ) (hd : d ≤ M) :
    Nat.card (residueDivisibilitySubgroup p M d) = p ^ (M - d) := by
  rw [residueDivisibilitySubgroup, Nat.card_zmultiples,
    ZMod.addOrderOf_coe (p ^ d) (pow_ne_zero M (Fact.out : p.Prime).ne_zero),
    Nat.gcd_eq_right_iff_dvd.mpr (Nat.pow_dvd_pow p hd), Nat.pow_div hd (Fact.out : p.Prime).pos]

/-- The subgroup's literal predicate is multiplication by the indicated power. -/
theorem mem_residueDivisibilitySubgroup_iff (M d : ℕ) (x : ZMod (p ^ M)) :
    x ∈ residueDivisibilitySubgroup p M d ↔
      ∃ y : ZMod (p ^ M), (p : ZMod (p ^ M)) ^ d * y = x := by
  rw [residueDivisibilitySubgroup, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k : ZMod (p ^ M)), ?_⟩
    simpa only [zsmul_eq_mul, Nat.cast_pow, mul_comm] using hk
  · rintro ⟨y, hy⟩
    refine ⟨(y.val : ℤ), ?_⟩
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Nat.cast_pow, mul_comm]
    exact hy

/-- Independent admissible entries, bundled as an exact equivalence. -/
def constrainedResidueMatrixEquiv (N M : ℕ) (d : Fin N → Fin N → ℕ) :
    {A : Matrix (Fin N) (Fin N) (ZMod (p ^ M)) //
      ∀ i j, A i j ∈ residueDivisibilitySubgroup p M (d i j)} ≃
        ((i j : Fin N) → residueDivisibilitySubgroup p M (d i j)) where
  toFun A i j := ⟨A.val i j, A.property i j⟩
  invFun A := ⟨fun i j => (A i j).val, fun i j => (A i j).property⟩
  left_inv _A := rfl
  right_inv _A := rfl

/-- The exact product count for all entrywise divisibility constraints, before
imposing invertibility. -/
theorem card_constrainedResidueMatrix (N M : ℕ) (d : Fin N → Fin N → ℕ)
    (hd : ∀ i j, d i j ≤ M) :
    Nat.card {A : Matrix (Fin N) (Fin N) (ZMod (p ^ M)) //
      ∀ i j, A i j ∈ residueDivisibilitySubgroup p M (d i j)} =
        ∏ i : Fin N, ∏ j : Fin N, p ^ (M - d i j) := by
  rw [Nat.card_congr (constrainedResidueMatrixEquiv p N M d), Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Nat.card_pi]
  simp only [card_residueDivisibilitySubgroup p M _ (hd i _)]

/-- The exponent in the finite divisibility count. -/
theorem card_constrainedResidueMatrix_pow (N M : ℕ) (d : Fin N → Fin N → ℕ)
    (hd : ∀ i j, d i j ≤ M) :
    Nat.card {A : Matrix (Fin N) (Fin N) (ZMod (p ^ M)) //
      ∀ i j, A i j ∈ residueDivisibilitySubgroup p M (d i j)} =
        p ^ (∑ i : Fin N, ∑ j : Fin N, (M - d i j)) := by
  rw [card_constrainedResidueMatrix p N M d hd]
  simp only [Finset.prod_pow_eq_pow_sum]

/-- Divisibility at a coarser precision is exactly the same residue constraint
at any finer precision. -/
theorem toZModPow_mem_divisibility_iff (M d : ℕ) (hd : d ≤ M) (x : ℤ_[p]) :
    PadicInt.toZModPow M x ∈ residueDivisibilitySubgroup p M d ↔
      ‖x‖ ≤ (p : ℝ) ^ (-(d : ℤ)) := by
  rw [mem_residueDivisibilitySubgroup_iff,
    PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    have hdiff : (p : ℤ_[p]) ^ M ∣ x - (p : ℤ_[p]) ^ d * (y.val : ℤ_[p]) := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      simp only [map_sub, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val]
      rw [hy, sub_self]
    have hsmall : (p : ℤ_[p]) ^ d ∣ x - (p : ℤ_[p]) ^ d * (y.val : ℤ_[p]) :=
      dvd_trans (pow_dvd_pow (p : ℤ_[p]) hd) hdiff
    have hsum := dvd_add hsmall (dvd_mul_right ((p : ℤ_[p]) ^ d) (y.val : ℤ_[p]))
    simpa only [sub_add_cancel] using hsum
  · rintro ⟨y, rfl⟩
    refine ⟨PadicInt.toZModPow M y, ?_⟩
    simp only [map_mul, map_pow, map_natCast]

/-- The nonnegative entry-depth imposed by the diagonal conjugation. -/
def stabilizerEntryDepth {N : ℕ} (k : IntegerSpectrum N) (i j : Fin N) : ℕ :=
  (k.val j - k.val i).toNat

theorem stabilizerEntryDepth_le_precision {N : ℕ} (k : IntegerSpectrum N) (i j : Fin N) :
    stabilizerEntryDepth k i j ≤ spectrumPrecision k := by
  exact Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.le_sup (f := fun j : Fin N => (k.val j - k.val i).toNat) (Finset.mem_univ j))

/-- Conjugation's norm bound is the corresponding nonnegative divisibility depth. -/
theorem norm_le_spectrum_diff_iff {N : ℕ} (k : IntegerSpectrum N) (i j : Fin N) (x : ℤ_[p]) :
    ‖(x : ℚ_[p])‖ ≤ (p : ℝ) ^ (k.val i - k.val j) ↔
      ‖x‖ ≤ (p : ℝ) ^ (-(stabilizerEntryDepth k i j : ℤ)) := by
  rw [PadicInt.norm_coe]
  by_cases h : 0 ≤ k.val j - k.val i
  · have hd : (stabilizerEntryDepth k i j : ℤ) = k.val j - k.val i := Int.toNat_of_nonneg h
    rw [hd, neg_sub]
  · have hle : k.val j - k.val i ≤ 0 := le_of_not_ge h
    have hd : stabilizerEntryDepth k i j = 0 := Int.toNat_eq_zero.mpr hle
    have hpow : 1 ≤ (p : ℝ) ^ (k.val i - k.val j) :=
      one_le_zpow₀ (prime_real_one_lt p).le (by omega)
    simp only [hd, Nat.cast_zero, neg_zero, zpow_zero]
    exact iff_of_true ((x.property).trans hpow) x.property

/-- The exact conjugation stabilizer is a literal entrywise divisibility
condition on its finite-precision reduction. No cardinal evaluation is assumed. -/
theorem mem_stabilizer_iff_reduction_divisibility {N : ℕ} (k : IntegerSpectrum N)
    (B : IntegralGL p N) :
    B ∈ integralConjugationStabilizer p (singularDiagonalUnit p k) ↔
      ∀ i j, PadicInt.toZModPow (spectrumPrecision k) (B.val i j) ∈
        residueDivisibilitySubgroup p (spectrumPrecision k) (stabilizerEntryDepth k i j) := by
  rw [mem_diagonalConjugationStabilizer_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  exact (norm_le_spectrum_diff_iff p k i j (B.val i j)).trans
    (toZModPow_mem_divisibility_iff p _ _ (stabilizerEntryDepth_le_precision k i j) (B.val i j)).symm

/-- The finite stabilizer image is exactly the set of invertible residue
matrices satisfying the actual entrywise depth constraints. -/
theorem mem_reduction_stabilizer_image_iff {N : ℕ} (k : IntegerSpectrum N)
    (A : (Matrix (Fin N) (Fin N) (ZMod (p ^ spectrumPrecision k)))ˣ) :
    A ∈ (integralConjugationStabilizer p (singularDiagonalUnit p k)).map
        (integralGLReductionHom p N (spectrumPrecision k)) ↔
      ∀ i j, A.val i j ∈ residueDivisibilitySubgroup p (spectrumPrecision k)
        (stabilizerEntryDepth k i j) := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact (mem_stabilizer_iff_reduction_divisibility p k B).mp hB
  · intro hA
    obtain ⟨B, hB⟩ := integralGLReductionHom_surjective p N (spectrumPrecision k) A
    refine ⟨B, ?_, hB⟩
    apply (mem_stabilizer_iff_reduction_divisibility p k B).mpr
    have hval := congrArg Units.val hB
    intro i j
    have hij := congrArg (fun C : Matrix (Fin N) (Fin N) (ZMod (p ^ spectrumPrecision k)) => C i j) hval
    change PadicInt.toZModPow (spectrumPrecision k) (B.val i j) = A.val i j at hij
    exact hij.symm ▸ hA i j

/-- The finite image cardinal is an explicit constrained-invertible-matrix
count; this is an equivalence, not an assumed numerical formula. -/
theorem reduction_stabilizer_image_card {N : ℕ} (k : IntegerSpectrum N) :
    Nat.card ((integralConjugationStabilizer p (singularDiagonalUnit p k)).map
      (integralGLReductionHom p N (spectrumPrecision k))) =
    Nat.card {A : (Matrix (Fin N) (Fin N) (ZMod (p ^ spectrumPrecision k)))ˣ //
      ∀ i j, A.val i j ∈ residueDivisibilitySubgroup p (spectrumPrecision k)
        (stabilizerEntryDepth k i j)} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun A => mem_reduction_stabilizer_image_iff p k A)

/-- The actual stabilizer index is the ratio of the full finite GL cardinal to
the explicit constrained-unit cardinal, with no residual image hypothesis. -/
theorem diagonalStabilizer_index_eq_explicit_card_div {N : ℕ} (k : IntegerSpectrum N) :
    (integralConjugationStabilizer p (singularDiagonalUnit p k)).index =
      Nat.card ((Matrix (Fin N) (Fin N) (ZMod (p ^ spectrumPrecision k)))ˣ) /
        Nat.card {A : (Matrix (Fin N) (Fin N) (ZMod (p ^ spectrumPrecision k)))ˣ //
          ∀ i j, A.val i j ∈ residueDivisibilitySubgroup p (spectrumPrecision k)
            (stabilizerEntryDepth k i j)} := by
  let f := integralGLReductionHom p N (spectrumPrecision k)
  let H := integralConjugationStabilizer p (singularDiagonalUnit p k)
  have hker : f.ker ≤ H := reduction_ker_le_diagonalConjugationStabilizer p k _ (sub_le_spectrumPrecision k)
  rw [← H.index_map_eq (integralGLReductionHom_surjective p N _) hker,
    Subgroup.index_eq_card_div, reduction_stabilizer_image_card]

/-- Equal exponents impose no conjugation constraint: their stabilizer is the
entire integral general linear group. -/
theorem diagonalStabilizer_eq_top_of_constant {N : ℕ} (k : IntegerSpectrum N)
    (hconst : ∀ i j, k.val i = k.val j) :
    integralConjugationStabilizer p (singularDiagonalUnit p k) = ⊤ := by
  apply top_unique
  intro B hB
  apply (mem_diagonalConjugationStabilizer_iff p k B).mpr
  intro i j
  rw [hconst i j, sub_self, zpow_zero]
  exact (B.val i j).property

/-- The numerical stabilizer index in the equal-exponent case. -/
theorem diagonalStabilizer_index_one_of_constant {N : ℕ} (k : IntegerSpectrum N)
    (hconst : ∀ i j, k.val i = k.val j) :
    (integralConjugationStabilizer p (singularDiagonalUnit p k)).index = 1 := by
  rw [diagonalStabilizer_eq_top_of_constant p k hconst, Subgroup.index_top]

/-- A preimage set is exactly the disjoint union of its actual fibers. -/
def preimageSetEquivSigma {G H : Type*} (f : G → H) (S : Set H) :
    {x : G // f x ∈ S} ≃ Σ y : S, {x : G // f x = y.val} where
  toFun x := ⟨⟨f x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  invFun x := ⟨x.2.val, by rw [x.2.property]; exact x.1.property⟩
  left_inv _x := rfl
  right_inv x := by
    rcases x with ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
    change f x = y at hx
    subst y
    rfl

/-- The exact finite lifting count for any surjective additive group hom:
each admissible residue contributes one full kernel fiber. -/
theorem card_preimage_addHom {G H : Type*} [AddGroup G] [AddGroup H] [Finite G] [Finite H]
    (f : G →+ H) (hf : Function.Surjective f) (S : Set H) :
    Nat.card {x : G // f x ∈ S} = Nat.card S * Nat.card f.ker := by
  let : Fintype S := Fintype.ofFinite S
  rw [Nat.card_congr (preimageSetEquivSigma f S)]
  have e : (Σ y : S, {x : G // f x = y.val}) ≃ Σ _y : S, f.ker :=
    Equiv.sigmaCongrRight (fun y => AddMonoidHom.fiberEquivKerOfSurjective hf y.val)
  rw [Nat.card_congr e, Nat.card_sigma]
  simp

/-- Every unital reduction from a prime-power residue ring to the residue field
has exactly the scalar p-divisibility subgroup as additive kernel. -/
theorem residueRingHom_ker_eq_divisibility (M : ℕ)
    (f : ZMod (p ^ M) →+* ZMod p) :
    f.toAddMonoidHom.ker = residueDivisibilitySubgroup p M 1 := by
  apply AddSubgroup.ext
  intro x
  change f x = 0 ↔ _
  rw [mem_residueDivisibilitySubgroup_iff]
  simp only [pow_one]
  constructor
  · intro hx
    have hval : f (x.val : ZMod (p ^ M)) = 0 := by rwa [ZMod.natCast_zmod_val]
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at hval
    obtain ⟨y, hy⟩ := hval
    refine ⟨(y : ZMod (p ^ M)), ?_⟩
    rw [← Nat.cast_mul, ← hy, ZMod.natCast_zmod_val]
  · rintro ⟨y, hy⟩
    rw [← hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

/-- Every scalar residue modulo p has precisely p^(M-1) lifts modulo p^M. -/
theorem card_primePower_residue_fiber (M : ℕ) (hM : 1 ≤ M)
    (f : ZMod (p ^ M) →+* ZMod p) (y : ZMod p) :
    Nat.card {x : ZMod (p ^ M) // f x = y} = p ^ (M - 1) := by
  change Nat.card (f.toAddMonoidHom ⁻¹' {y}) = _
  rw [Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective (ZMod.ringHom_surjective f) y),
    residueRingHom_ker_eq_divisibility, card_residueDivisibilitySubgroup p M 1 hM]

end PadicHua
