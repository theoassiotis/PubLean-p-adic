module

public import LeanPadic.Partition.FiniteSpectrum

/-! The signed partition coding of a finite integer spectrum. Positive rows and
reversed absolute negative rows are the actual padded partitions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical
namespace PadicHua

/-- A row vanishes precisely at and after the partition length. -/
theorem signed_partitionLength_le_iff (lam : Partition) (j : ℕ) :
    partitionLength lam ≤ j ↔ lam.val j = 0 := by
  constructor
  · exact partition_zero_of_length_le lam j
  · intro hj
    apply Nat.find_min'
    intro i hi
    exact Nat.eq_zero_of_le_zero ((lam.property.1 hi).trans_eq hj)

theorem signed_row_pos_iff (lam : Partition) (j : ℕ) :
    0 < lam.val j ↔ j < partitionLength lam := by
  have h := signed_partitionLength_le_iff lam j
  omega

theorem positiveSpectrumPartition_length_le {N : ℕ} (k : IntegerSpectrum N) :
    partitionLength (positiveSpectrumPartition k) ≤ N :=
  finiteAntitonePartition_length_le _ _

theorem negativeSpectrumPartition_length_le {N : ℕ} (k : IntegerSpectrum N) :
    partitionLength (negativeSpectrumPartition k) ≤ N :=
  finiteAntitonePartition_length_le _ _

@[simp] theorem positiveSpectrumPartition_apply {N : ℕ} (k : IntegerSpectrum N) (j : Fin N) :
    (positiveSpectrumPartition k).val j.val = (k.val j).toNat :=
  finiteAntitonePartition_apply _ _ _

@[simp] theorem negativeSpectrumPartition_apply {N : ℕ} (k : IntegerSpectrum N) (j : Fin N) :
    (negativeSpectrumPartition k).val j.val = (-k.val j.rev).toNat :=
  finiteAntitonePartition_apply _ _ _

theorem positiveSpectrumPartition_length_eq_card {N : ℕ} (k : IntegerSpectrum N) :
    partitionLength (positiveSpectrumPartition k) =
      (Finset.univ.filter (fun j : Fin N => 0 < k.val j)).card := by
  rw [← Finset.card_range (partitionLength (positiveSpectrumPartition k))]
  symm
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    apply Finset.mem_range.mpr
    apply (signed_row_pos_iff _ _).mp
    rw [positiveSpectrumPartition_apply]
    omega
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro j hj
    have hjL := Finset.mem_range.mp hj
    let jf : Fin N := ⟨j, hjL.trans_le (positiveSpectrumPartition_length_le k)⟩
    refine ⟨jf, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hp := (signed_row_pos_iff (positiveSpectrumPartition k) j).mpr hjL
    change 0 < (positiveSpectrumPartition k).val jf.val at hp
    rw [positiveSpectrumPartition_apply] at hp
    omega

theorem negativeSpectrumPartition_length_eq_card {N : ℕ} (k : IntegerSpectrum N) :
    partitionLength (negativeSpectrumPartition k) =
      (Finset.univ.filter (fun j : Fin N => k.val j < 0)).card := by
  rw [← Finset.card_range (partitionLength (negativeSpectrumPartition k))]
  symm
  apply Finset.card_bij (fun j _ => j.rev.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    apply Finset.mem_range.mpr
    apply (signed_row_pos_iff _ _).mp
    rw [negativeSpectrumPartition_apply, Fin.rev_rev]
    omega
  · intro a ha b hb hab
    exact Fin.rev_injective (Fin.ext hab)
  · intro j hj
    have hjL := Finset.mem_range.mp hj
    let jf : Fin N := ⟨j, hjL.trans_le (negativeSpectrumPartition_length_le k)⟩
    refine ⟨jf.rev, ?_, by simp [jf]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hp := (signed_row_pos_iff (negativeSpectrumPartition k) j).mpr hjL
    change 0 < (negativeSpectrumPartition k).val jf.val at hp
    rw [negativeSpectrumPartition_apply] at hp
    omega

theorem spectrumPartition_length_add_le {N : ℕ} (k : IntegerSpectrum N) :
    partitionLength (positiveSpectrumPartition k) +
      partitionLength (negativeSpectrumPartition k) ≤ N := by
  by_contra h
  have hpN := positiveSpectrumPartition_length_le k
  have hnN := negativeSpectrumPartition_length_le k
  let j : Fin N := ⟨partitionLength (positiveSpectrumPartition k) - 1, by omega⟩
  have hp : 0 < (positiveSpectrumPartition k).val j.val :=
    (signed_row_pos_iff _ _).mpr (by dsimp [j]; omega)
  have hn : 0 < (negativeSpectrumPartition k).val j.rev.val :=
    (signed_row_pos_iff _ _).mpr (by simp only [Fin.val_rev]; dsimp [j]; omega)
  rw [positiveSpectrumPartition_apply] at hp
  rw [negativeSpectrumPartition_apply, Fin.rev_rev] at hn
  omega

/-- Actual positive/negative partition pairs with room for the zero exponents. -/
def SignedPartitionPair (N : ℕ) :=
  {lam : Partition × Partition // partitionLength lam.1 + partitionLength lam.2 ≤ N}

/-- Split an integer spectrum into its positive and reversed negative rows. -/
def integerSpectrumSignedPair {N : ℕ} (k : IntegerSpectrum N) : SignedPartitionPair N :=
  ⟨(positiveSpectrumPartition k, negativeSpectrumPartition k),
    spectrumPartition_length_add_le k⟩

/-- Decode the pair by subtracting the reversed second row. -/
def signedPairIntegerSpectrum {N : ℕ} (lam : SignedPartitionPair N) : IntegerSpectrum N :=
  ⟨fun j => (lam.val.1.val j.val : ℤ) - (lam.val.2.val j.rev.val : ℤ), by
    intro a b hab
    have hp := lam.val.1.property.1 (show a.val ≤ b.val from hab)
    have hn := lam.val.2.property.1 (show b.rev.val ≤ a.rev.val from Fin.rev_le_rev.mpr hab)
    change (lam.val.1.val b.val : ℤ) - (lam.val.2.val b.rev.val : ℤ) ≤
      (lam.val.1.val a.val : ℤ) - (lam.val.2.val a.rev.val : ℤ)
    omega⟩

theorem signedPair_rows_disjoint {N : ℕ} (lam : SignedPartitionPair N) (j : Fin N) :
    lam.val.1.val j.val = 0 ∨ lam.val.2.val j.rev.val = 0 := by
  by_cases hp : partitionLength lam.val.1 ≤ j.val
  · exact Or.inl (partition_zero_of_length_le _ _ hp)
  · right
    apply partition_zero_of_length_le
    have h := lam.property
    simp only [Fin.val_rev]
    omega

@[simp] theorem signedPairIntegerSpectrum_positive {N : ℕ} (lam : SignedPartitionPair N)
    (j : Fin N) : ((signedPairIntegerSpectrum lam).val j).toNat = lam.val.1.val j.val := by
  obtain hp | hn := signedPair_rows_disjoint lam j
  · simp only [signedPairIntegerSpectrum, hp, Nat.cast_zero, zero_sub]
    omega
  · change ((lam.val.1.val j.val : ℤ) - (lam.val.2.val j.rev.val : ℤ)).toNat = _
    rw [hn]
    simp

@[simp] theorem signedPairIntegerSpectrum_negative {N : ℕ} (lam : SignedPartitionPair N)
    (j : Fin N) : (-(signedPairIntegerSpectrum lam).val j.rev).toNat = lam.val.2.val j.val := by
  obtain hp | hn := signedPair_rows_disjoint lam j.rev
  · simp only [signedPairIntegerSpectrum, Fin.rev_rev, hp, Nat.cast_zero, zero_sub, neg_neg]
    omega
  · simp only [Fin.rev_rev] at hn
    simp only [signedPairIntegerSpectrum, Fin.rev_rev, hn, Nat.cast_zero, sub_zero]
    omega

@[simp] theorem signedPairIntegerSpectrum_integerSpectrumSignedPair {N : ℕ}
    (k : IntegerSpectrum N) : signedPairIntegerSpectrum (integerSpectrumSignedPair k) = k := by
  apply Subtype.ext
  funext j
  change ((positiveSpectrumPartition k).val j.val : ℤ) -
    ((negativeSpectrumPartition k).val j.rev.val : ℤ) = k.val j
  rw [positiveSpectrumPartition_apply, negativeSpectrumPartition_apply, Fin.rev_rev]
  omega

@[simp] theorem integerSpectrumSignedPair_signedPairIntegerSpectrum {N : ℕ}
    (lam : SignedPartitionPair N) : integerSpectrumSignedPair (signedPairIntegerSpectrum lam) = lam := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext j
    change (positiveSpectrumPartition (signedPairIntegerSpectrum lam)).val j = lam.val.1.val j
    by_cases hj : j < N
    · rw [show j = (⟨j, hj⟩ : Fin N).val from rfl, positiveSpectrumPartition_apply,
        signedPairIntegerSpectrum_positive]
    · rw [partition_zero_of_length_le _ _ (by
        have := positiveSpectrumPartition_length_le (signedPairIntegerSpectrum lam); omega),
        partition_zero_of_length_le _ _ (by have := lam.property; omega)]
  · apply Subtype.ext
    funext j
    change (negativeSpectrumPartition (signedPairIntegerSpectrum lam)).val j = lam.val.2.val j
    by_cases hj : j < N
    · rw [show j = (⟨j, hj⟩ : Fin N).val from rfl, negativeSpectrumPartition_apply,
        signedPairIntegerSpectrum_negative]
    · rw [partition_zero_of_length_le _ _ (by
        have := negativeSpectrumPartition_length_le (signedPairIntegerSpectrum lam); omega),
        partition_zero_of_length_le _ _ (by have := lam.property; omega)]

/-- The signed partition coding is a bijection, including dimension zero. -/
def integerSpectrumSignedPairEquiv (N : ℕ) : IntegerSpectrum N ≃ SignedPartitionPair N where
  toFun := integerSpectrumSignedPair
  invFun := signedPairIntegerSpectrum
  left_inv := signedPairIntegerSpectrum_integerSpectrumSignedPair
  right_inv := integerSpectrumSignedPair_signedPairIntegerSpectrum

/-- Positive source multiplicities agree with the positive partition. -/
theorem finiteMultiplicity_positiveSpectrumPartition {N : ℕ} (k : IntegerSpectrum N)
    {m : ℕ} (hm : 0 < m) :
    finiteMultiplicity k (m : ℤ) = multiplicity (positiveSpectrumPartition k) m := by
  unfold finiteMultiplicity multiplicity
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hp : 0 < (positiveSpectrumPartition k).val j.val := by
      rw [positiveSpectrumPartition_apply, hj]
      simpa using hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((signed_row_pos_iff _ _).mp hp),
      by rw [positiveSpectrumPartition_apply, hj]; simp⟩
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    let jf : Fin N := ⟨j, hj.1.trans_le (positiveSpectrumPartition_length_le k)⟩
    refine ⟨jf, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hrow : (k.val jf).toNat = m := by
      rw [← positiveSpectrumPartition_apply]; exact hj.2
    omega

/-- Negative source multiplicities agree with the reversed negative partition. -/
theorem finiteMultiplicity_negativeSpectrumPartition {N : ℕ} (k : IntegerSpectrum N)
    {m : ℕ} (hm : 0 < m) :
    finiteMultiplicity k (-(m : ℤ)) = multiplicity (negativeSpectrumPartition k) m := by
  unfold finiteMultiplicity multiplicity
  apply Finset.card_bij (fun j _ => j.rev.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have heq : (negativeSpectrumPartition k).val j.rev.val = m := by
      rw [negativeSpectrumPartition_apply, Fin.rev_rev, hj]
      simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((signed_row_pos_iff _ _).mp (by rw [heq]; exact hm)), heq⟩
  · intro a ha b hb hab
    exact Fin.rev_injective (Fin.ext hab)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    let jf : Fin N := ⟨j, hj.1.trans_le (negativeSpectrumPartition_length_le k)⟩
    refine ⟨jf.rev, ?_, by simp [jf]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hrow : (-k.val jf.rev).toNat = m := by
      rw [← negativeSpectrumPartition_apply]; exact hj.2
    omega

/-- The zero multiplicity is exactly the gap between the two partition lengths. -/
theorem finiteMultiplicity_zero_signed {N : ℕ} (k : IntegerSpectrum N) :
    finiteMultiplicity k 0 = N - (partitionLength (positiveSpectrumPartition k) +
      partitionLength (negativeSpectrumPartition k)) := by
  let pos := Finset.univ.filter (fun j : Fin N => 0 < k.val j)
  let neg := Finset.univ.filter (fun j : Fin N => k.val j < 0)
  have hd : Disjoint pos neg := by
    apply Finset.disjoint_left.mpr
    intro j hp hn
    simp only [pos, neg, Finset.mem_filter, Finset.mem_univ, true_and] at hp hn
    omega
  have heq : Finset.univ.filter (fun j : Fin N => k.val j = 0) =
      Finset.univ \ (pos ∪ neg) := by
    ext j
    simp only [pos, neg, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_union]
    omega
  rw [finiteMultiplicity, heq, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin]
  rw [positiveSpectrumPartition_length_eq_card, negativeSpectrumPartition_length_eq_card]

/-- Group an arbitrary multiplicity factor into its zero, positive, and negative blocks. -/
theorem finiteMultiplicity_product_signed {N : ℕ} (k : IntegerSpectrum N)
    (f : ℕ → ℝ) (hf : f 0 = 1) :
    (∏ i ∈ Finset.univ.image k.val, f (finiteMultiplicity k i)) =
      f (N - (partitionLength (positiveSpectrumPartition k) +
        partitionLength (negativeSpectrumPartition k))) *
      (∏ i ∈ Finset.range (partitionHeight (positiveSpectrumPartition k)),
        f (multiplicity (positiveSpectrumPartition k) (i + 1))) *
      (∏ i ∈ Finset.range (partitionHeight (negativeSpectrumPartition k)),
        f (multiplicity (negativeSpectrumPartition k) (i + 1))) := by
  let hp := partitionHeight (positiveSpectrumPartition k)
  let hn := partitionHeight (negativeSpectrumPartition k)
  let pos : Finset ℤ := (Finset.range hp).image (fun m : ℕ => (m : ℤ) + 1)
  let neg : Finset ℤ := (Finset.range hn).image (fun m : ℕ => -((m : ℤ) + 1))
  have hzp : Disjoint ({0} : Finset ℤ) pos := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_singleton] at hi
    omega
  have hzn : Disjoint (({0} : Finset ℤ) ∪ pos) neg := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hj
    rcases Finset.mem_union.mp hi with hi | hi
    · simp only [Finset.mem_singleton] at hi
      omega
    · obtain ⟨l, hl, heql⟩ := Finset.mem_image.mp hi
      omega
  have hsub : Finset.univ.image k.val ⊆ ({0} ∪ pos) ∪ neg := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hb := integerSpectrum_bounds k j
    by_cases hz : k.val j = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa using hz))
    · by_cases hpos : 0 < k.val j
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨(k.val j).toNat - 1, Finset.mem_range.mpr ?_, ?_⟩
        · dsimp [hp]; omega
        · omega
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨(-k.val j).toNat - 1, Finset.mem_range.mpr ?_, ?_⟩
        · dsimp [hn]; omega
        · omega
  calc
    _ = ∏ i ∈ (({0} ∪ pos) ∪ neg), f (finiteMultiplicity k i) := by
      apply Finset.prod_subset hsub
      intro i hi hnot
      have hz : finiteMultiplicity k i = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro j hj heq
        exact hnot (Finset.mem_image.mpr ⟨j, hj, heq⟩)
      rw [hz, hf]
    _ = _ := by
      rw [Finset.prod_union hzn, Finset.prod_union hzp, Finset.prod_singleton,
        finiteMultiplicity_zero_signed]
      have hpp : (∏ i ∈ pos, f (finiteMultiplicity k i)) =
          ∏ m ∈ Finset.range hp, f (multiplicity (positiveSpectrumPartition k) (m + 1)) := by
        rw [show pos = (Finset.range hp).image (fun m : ℕ => (m : ℤ) + 1) from rfl,
          Finset.prod_image]
        · apply Finset.prod_congr rfl
          intro m hm
          exact congrArg f (by simpa only [Nat.cast_succ, Nat.succ_eq_add_one] using
            finiteMultiplicity_positiveSpectrumPartition k (Nat.succ_pos m))
        · intro a ha b hb hab
          dsimp only at hab
          omega
      have hnp : (∏ i ∈ neg, f (finiteMultiplicity k i)) =
          ∏ m ∈ Finset.range hn, f (multiplicity (negativeSpectrumPartition k) (m + 1)) := by
        rw [show neg = (Finset.range hn).image (fun m : ℕ => -((m : ℤ) + 1)) from rfl,
          Finset.prod_image]
        · apply Finset.prod_congr rfl
          intro m hm
          exact congrArg f (by simpa only [Nat.cast_succ, Nat.succ_eq_add_one] using
            finiteMultiplicity_negativeSpectrumPartition k (Nat.succ_pos m))
        · intro a ha b hb hab
          dsimp only at hab
          omega
      rw [hpp, hnp]

/-- The exact denominator in the finite spectral law, including zero multiplicity. -/
theorem finiteMultiplicity_qPochhammer_product_signed {N : ℕ} (k : IntegerSpectrum N)
    (t : ℝ) :
    (∏ i ∈ Finset.univ.image k.val, qPochhammer t t (finiteMultiplicity k i)) =
      qPochhammer t t (N - (partitionLength (positiveSpectrumPartition k) +
        partitionLength (negativeSpectrumPartition k))) *
      hallLittlewoodB t (positiveSpectrumPartition k) *
      hallLittlewoodB t (negativeSpectrumPartition k) := by
  exact finiteMultiplicity_product_signed k (qPochhammer t t) (by simp [qPochhammer])

/-- Proposition 3.1 in the exact signed partition coordinates used for normalization. -/
theorem finiteSingularWeight_signed (p : ℕ) [Fact p.Prime] (s : ℝ) {N : ℕ}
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
          hallLittlewoodB (q p) (negativeSpectrumPartition k)) := by
  rw [finiteSingularWeight, integerSpectrum_hua_exponent,
    finiteMultiplicity_qPochhammer_product_signed]

/-- Separate positive and negative partition factors in the finite spectral law. -/
theorem finiteSingularWeight_signed_factor (p : ℕ) [Fact p.Prime] (s : ℝ) {N : ℕ}
    (k : IntegerSpectrum N) :
    finiteSingularWeight p s N k =
      (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
        (((p : ℝ) ^ (-(columnSquareSum (positiveSpectrumPartition k) : ℝ) -
          s * partitionSize (positiveSpectrumPartition k)) /
          hallLittlewoodB (q p) (positiveSpectrumPartition k)) *
        ((p : ℝ) ^ (-(columnSquareSum (negativeSpectrumPartition k) : ℝ)) /
          hallLittlewoodB (q p) (negativeSpectrumPartition k))) /
        qPochhammer (q p) (q p) (N - (partitionLength (positiveSpectrumPartition k) +
          partitionLength (negativeSpectrumPartition k))) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  rw [finiteSingularWeight_signed]
  rw [show -s * (partitionSize (positiveSpectrumPartition k) : ℝ) -
      (columnSquareSum (positiveSpectrumPartition k) : ℝ) -
      (columnSquareSum (negativeSpectrumPartition k) : ℝ) =
      (-(columnSquareSum (positiveSpectrumPartition k) : ℝ) -
        s * partitionSize (positiveSpectrumPartition k)) +
        (-(columnSquareSum (negativeSpectrumPartition k) : ℝ)) by ring,
    Real.rpow_add hp]
  ring

@[simp] theorem positiveSpectrumPartition_signedPairIntegerSpectrum {N : ℕ}
    (lam : SignedPartitionPair N) :
    positiveSpectrumPartition (signedPairIntegerSpectrum lam) = lam.val.1 :=
  congrArg (fun x : SignedPartitionPair N => x.val.1)
    (integerSpectrumSignedPair_signedPairIntegerSpectrum lam)

@[simp] theorem negativeSpectrumPartition_signedPairIntegerSpectrum {N : ℕ}
    (lam : SignedPartitionPair N) :
    negativeSpectrumPartition (signedPairIntegerSpectrum lam) = lam.val.2 :=
  congrArg (fun x : SignedPartitionPair N => x.val.2)
    (integerSpectrumSignedPair_signedPairIntegerSpectrum lam)

end PadicHua
