module

public import LeanPadic.Definitions

/-! Compatibility of the padded partition coding with the nonnegative,
eventually-zero parameter space in arXiv:2009.04762v2. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical

namespace PadicHua

/-- The finite row bound really bounds the support. -/
theorem partition_zero_of_length_le (lam : Partition) (j : ℕ)
    (hj : partitionLength lam ≤ j) : lam.val j = 0 :=
  Nat.find_spec lam.property.2 j hj

/-- Casting padded natural parts into integer exponents loses no information. -/
theorem partitionParameter_injective : Function.Injective partitionParameter := by
  intro lam mu h
  apply Subtype.ext
  funext j
  have hj := congrArg (fun k : Delta => k.val j) h
  change ((lam.val j : ℤ) : Exponent) = ((mu.val j : ℤ) : Exponent) at hj
  exact_mod_cast WithBot.coe_injective hj

private theorem exponent_nat_recovery (x : Exponent) (hx : 0 ≤ x) :
    (((x.unbotD 0).toNat : ℤ) : Exponent) = x := by
  cases x using WithBot.recBotCoe with
  | bot => exact False.elim (WithBot.not_coe_le_bot 0 hx)
  | coe z =>
    have hz : (0 : ℤ) ≤ z := WithBot.coe_le_coe.mp hx
    simp [Int.toNat_of_nonneg hz]

/-- The partition image is precisely the nonnegative eventually-zero stratum. -/
theorem range_partitionParameter : Set.range partitionParameter = deltaZero := by
  ext k
  constructor
  · rintro ⟨lam, rfl⟩
    constructor
    · intro j
      change (0 : Exponent) ≤ ((lam.val j : ℤ) : Exponent)
      exact WithBot.coe_le_coe.mpr (Int.natCast_nonneg _)
    · obtain ⟨M, hM⟩ := lam.property.2
      refine ⟨M, fun j hj => ?_⟩
      change ((lam.val j : ℤ) : Exponent) = 0
      rw [hM j hj]
      rfl
  · intro hk
    obtain ⟨hpos, M, hM⟩ := hk
    let row : ℕ → ℕ := fun j => (k.val j).unbotD 0 |>.toNat
    have hrow (j : ℕ) : ((row j : ℤ) : Exponent) = k.val j :=
      exponent_nat_recovery (k.val j) (hpos j)
    have hanti : Antitone row := by
      intro a b hab
      have h : ((row b : ℤ) : Exponent) ≤ ((row a : ℤ) : Exponent) := by
        rw [hrow, hrow]
        exact k.property hab
      exact_mod_cast WithBot.coe_le_coe.mp h
    have hzero : ∀ j, M ≤ j → row j = 0 := by
      intro j hj
      have h := hrow j
      rw [hM j hj] at h
      have hh : (row j : ℤ) = 0 := WithBot.coe_injective h
      exact_mod_cast hh
    refine ⟨⟨row, hanti, M, hzero⟩, ?_⟩
    apply Subtype.ext
    funext j
    exact hrow j

/-- Partitions are countable: a finite row bound and its finite tuple encode them. -/
theorem partition_countable : Countable Partition := by
  let code : Partition → Σ n : ℕ, Fin n → ℕ :=
    fun lam => ⟨partitionLength lam, fun j => lam.val j.val⟩
  let decode : (Σ n : ℕ, Fin n → ℕ) → (ℕ → ℕ) :=
    fun c j => if hj : j < c.1 then c.2 ⟨j, hj⟩ else 0
  have hdecode (lam : Partition) : decode (code lam) = lam.val := by
    funext j
    dsimp [decode, code]
    split_ifs with hj
    · rfl
    · exact (partition_zero_of_length_le lam j (Nat.le_of_not_gt hj)).symm
  apply Function.Injective.countable (f := code)
  intro lam mu h
  apply Subtype.ext
  rw [← hdecode lam, ← hdecode mu, h]

/-- The coding map is measurable for the inherited product/subtype sigma algebras. -/
theorem partitionParameter_measurable : Measurable partitionParameter := by
  let : Countable Partition := partition_countable
  exact measurable_of_countable _

/-- The complete partition coding compatibility proposition. -/
theorem partition_coding :
    Function.Injective partitionParameter ∧
      Set.range partitionParameter = deltaZero ∧ Measurable partitionParameter ∧
      Countable Partition ∧
      (∀ (lam : Partition) (j : ℕ), partitionLength lam ≤ j → lam.val j = 0) :=
  ⟨partitionParameter_injective, range_partitionParameter, partitionParameter_measurable,
    partition_countable, partition_zero_of_length_le⟩

end PadicHua
