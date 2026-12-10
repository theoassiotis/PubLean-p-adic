module

public import LeanPadic.Markov.PathChain
public import LeanPadic.Partition.MarkovPath
public import LeanPadic.Partition.Coding

/-! Discrete column-path coding for equation (8) in arXiv:2009.04762v2. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped BigOperators Classical ENNReal

namespace PadicHua

/-- The conjugate partition is the sequence of column lengths. -/
def conjugatePartition (lam : Partition) : Partition :=
  ⟨columnLength lam, columnLength_antitone lam, partitionHeight lam,
    fun i hi => columnLength_eq_zero_of_height_le lam i hi⟩

/-- A cell lies in a column precisely when its transposed cell lies in a row. -/
theorem partition_cell_transpose_iff (lam : Partition) (i j : ℕ) :
    j < columnLength lam i ↔ i < lam.val j := by
  rw [partition_mem_column_iff]
  constructor
  · rintro ⟨hj, hcell⟩
    omega
  · intro hcell
    have hj : j < partitionLength lam := by
      by_contra hn
      rw [partition_zero_of_length_le lam j (Nat.le_of_not_gt hn)] at hcell
      omega
    exact ⟨hj, by omega⟩

/-- Taking the conjugate twice recovers the original padded row sequence. -/
@[simp] theorem conjugatePartition_involutive (lam : Partition) :
    conjugatePartition (conjugatePartition lam) = lam := by
  apply Subtype.ext
  funext j
  apply eq_of_forall_lt_iff
  intro i
  change i < columnLength (conjugatePartition lam) j ↔ i < lam.val j
  rw [partition_cell_transpose_iff]
  change j < columnLength lam i ↔ i < lam.val j
  exact partition_cell_transpose_iff lam i j

/-- The column path uniquely determines a partition. -/
theorem columnLength_injective : Function.Injective columnLength := by
  intro lam mu h
  have hc : conjugatePartition lam = conjugatePartition mu := Subtype.ext h
  have hh := congrArg conjugatePartition hc
  simpa only [conjugatePartition_involutive] using hh

/-- Row and column representations of finite decreasing paths are equivalent. -/
def conjugatePartitionEquiv : Partition ≃ Partition where
  toFun := conjugatePartition
  invFun := conjugatePartition
  left_inv := conjugatePartition_involutive
  right_inv := conjugatePartition_involutive

variable (p : ℕ) [Fact p.Prime]

/-- An absorbed decreasing trajectory is identified by its finite initial block. -/
theorem huaPathMeasure_column_singleton (s : ℝ) [hs : Fact (-1 < s)] (lam : Partition) :
    huaPathMeasure p s {columnLength lam} = ENNReal.ofReal (partitionWeight p s lam) := by
  have heq : ({columnLength lam} : Set (ℕ → ℕ)) =ᵐ[huaPathMeasure p s]
      pathCylinder (partitionHeight lam) (columnLength lam) := by
    filter_upwards [huaPathMeasure_antitone p s] with ω hω
    apply propext
    change ω = columnLength lam ↔
      ∀ i : ℕ, i ≤ partitionHeight lam → ω i = columnLength lam i
    constructor
    · intro h i hi
      rw [h]
    · intro h
      funext i
      by_cases hi : i ≤ partitionHeight lam
      · exact h i hi
      · have hzero : ω (partitionHeight lam) = 0 := by
          rw [h _ le_rfl, columnLength_eq_zero_of_height_le lam _ le_rfl]
        have hωi : ω i ≤ ω (partitionHeight lam) := hω (by omega)
        have hcoli : columnLength lam i = 0 :=
          columnLength_eq_zero_of_height_le lam i (by omega)
        omega
  rw [measure_congr heq, huaPathMeasure_cylinder,
    markov_path_weight_eq_partitionWeight p hs.out]

/-- Almost every chain path is the column sequence of a unique partition. -/
theorem huaPathMeasure_column_support (s : ℝ) [Fact (-1 < s)] :
    ∀ᵐ ω ∂huaPathMeasure p s, ω ∈ Set.range columnLength := by
  filter_upwards [huaPathMeasure_partition_support p s] with ω hω
  let lam : Partition := ⟨ω, hω⟩
  refine ⟨conjugatePartition lam, ?_⟩
  exact congrArg Subtype.val (conjugatePartition_involutive lam)

/-- The countable column-path image has full trajectory probability. -/
theorem huaPathMeasure_range_columns (s : ℝ) [Fact (-1 < s)] :
    huaPathMeasure p s (Set.range columnLength) = 1 := by
  let : Countable Partition := partition_countable
  have hm : MeasurableSet (Set.range columnLength) := (Set.countable_range _).measurableSet
  have hc : huaPathMeasure p s (Set.range columnLength)ᶜ = 0 :=
    ae_iff.mp (huaPathMeasure_column_support p s)
  have h := measure_add_measure_compl (μ := huaPathMeasure p s) hm
  simpa only [hc, add_zero, measure_univ] using h

/-- The actual atomic weights of equation (8) sum to one, without rescaling. -/
theorem partitionWeight_tsum_ofReal {s : ℝ} (hs : -1 < s) :
    (∑' lam : Partition, ENNReal.ofReal (partitionWeight p s lam)) = 1 := by
  let : Fact (-1 < s) := ⟨hs⟩
  let : Countable Partition := partition_countable
  have hdis : Pairwise (fun lam mu : Partition =>
      Disjoint ({columnLength lam} : Set (ℕ → ℕ)) {columnLength mu}) := by
    intro lam mu hne
    rw [Set.disjoint_left]
    intro ω hωlam hωmu
    simp only [Set.mem_singleton_iff] at hωlam hωmu
    exact hne (columnLength_injective (hωlam.symm.trans hωmu))
  have hset : (⋃ lam : Partition, ({columnLength lam} : Set (ℕ → ℕ))) =
      Set.range columnLength := by
    ext ω
    simp
  calc
    _ = ∑' lam : Partition, huaPathMeasure p s {columnLength lam} := by
      apply tsum_congr
      intro lam
      exact (huaPathMeasure_column_singleton p s lam).symm
    _ = huaPathMeasure p s (⋃ lam : Partition, ({columnLength lam} : Set (ℕ → ℕ))) :=
      (measure_iUnion hdis (fun lam => measurableSet_singleton _)).symm
    _ = 1 := by rw [hset, huaPathMeasure_range_columns]

/-- The equation (8) normalization proposition. -/
theorem partition_normalization {s : ℝ} (hs : -1 < s) :
    (∀ lam : Partition, 0 ≤ partitionWeight p s lam) ∧
      (∑' lam : Partition, ENNReal.ofReal (partitionWeight p s lam)) = 1 :=
  ⟨fun lam => (partitionWeight_pos p hs lam).le, partitionWeight_tsum_ofReal p hs⟩

/-- The exact atomic partition law is a probability measure. -/
theorem partitionLaw_isProbabilityMeasure {s : ℝ} (hs : -1 < s) :
    IsProbabilityMeasure (partitionLaw p s) := by
  constructor
  simp only [partitionLaw, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact partitionWeight_tsum_ofReal p hs

/-- Every measurable trajectory event is the sum of its partition-column atoms. -/
theorem huaPathMeasure_apply_eq_tsum (s : ℝ) [Fact (-1 < s)]
    (B : Set (ℕ → ℕ)) (hB : MeasurableSet B) :
    huaPathMeasure p s B =
      ∑' lam : Partition, if columnLength lam ∈ B then
        ENNReal.ofReal (partitionWeight p s lam) else 0 := by
  let : Countable Partition := partition_countable
  have hdis : Pairwise (fun lam mu : Partition =>
      Disjoint (({columnLength lam} : Set (ℕ → ℕ)) ∩ B) ({columnLength mu} ∩ B)) := by
    intro lam mu hne
    rw [Set.disjoint_left]
    rintro ω ⟨hωlam, hωB⟩ ⟨hωmu, hωB'⟩
    simp only [Set.mem_singleton_iff] at hωlam hωmu
    exact hne (columnLength_injective (hωlam.symm.trans hωmu))
  have hcover : (⋃ lam : Partition, ({columnLength lam} : Set (ℕ → ℕ)) ∩ B) =
      B ∩ Set.range columnLength := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨lam, heq, hmem⟩
      exact ⟨hmem, lam, heq.symm⟩
    · rintro ⟨hmem, lam, heq⟩
      exact ⟨lam, heq.symm, hmem⟩
  have heq : B ∩ Set.range columnLength =ᵐ[huaPathMeasure p s] B := by
    filter_upwards [huaPathMeasure_column_support p s] with ω hω
    apply propext
    exact and_iff_left hω
  calc
    _ = huaPathMeasure p s (⋃ lam : Partition, ({columnLength lam} : Set (ℕ → ℕ)) ∩ B) := by
      rw [hcover]
      exact (measure_congr heq).symm
    _ = ∑' lam : Partition, huaPathMeasure p s ({columnLength lam} ∩ B) :=
      measure_iUnion hdis (fun lam => (measurableSet_singleton _).inter hB)
    _ = _ := by
      apply tsum_congr
      intro lam
      by_cases hmem : columnLength lam ∈ B
      · simp only [Set.singleton_inter_of_mem hmem, ite_eq_left hmem,
          huaPathMeasure_column_singleton]
      · simp only [Set.singleton_inter_of_notMem hmem, ite_eq_right hmem, measure_empty]

/-- The prescribed partition law transported to columns is exactly the actual chain law. -/
theorem partitionLaw_preimage_columns (s : ℝ) [Fact (-1 < s)]
    (B : Set (ℕ → ℕ)) (hB : MeasurableSet B) :
    partitionLaw p s (columnLength ⁻¹' B) = huaPathMeasure p s B := by
  let : Countable Partition := partition_countable
  have hpre : MeasurableSet (columnLength ⁻¹' B) := (Set.to_countable _).measurableSet
  rw [partitionLaw, Measure.sum_apply _ hpre, huaPathMeasure_apply_eq_tsum p s B hB]
  apply tsum_congr
  intro lam
  by_cases hmem : columnLength lam ∈ B
  · simp [Measure.smul_apply, hmem]
  · simp [Measure.smul_apply, hmem]

/-- Full finite-history law in Theorem 1.8, for the actual equation (8) partition law. -/
theorem partitionLaw_cylinder {s : ℝ} (hs : -1 < s) (n : ℕ) (x : Fin (n + 1) → ℕ) :
    partitionLaw p s {lam | ∀ i : Fin (n + 1), columnLength lam i.val = x i} =
      ENNReal.ofReal (initialWeight p s (x 0) *
        ∏ i : Fin n, transitionWeight p s (x i.castSucc) (x i.succ)) := by
  let : Fact (-1 < s) := ⟨hs⟩
  let v : ℕ → ℕ := fun i => if hi : i < n + 1 then x ⟨i, hi⟩ else 0
  have hv (i : Fin (n + 1)) : v i.val = x i := by
    simp only [v, dite_eq_left i.isLt]
  have hset : {lam : Partition | ∀ i : Fin (n + 1), columnLength lam i.val = x i} =
      columnLength ⁻¹' pathCylinder n v := by
    ext lam
    change (∀ i : Fin (n + 1), columnLength lam i.val = x i) ↔
      ∀ i : ℕ, i ≤ n → columnLength lam i = v i
    constructor
    · intro h i hi
      have h' := h ⟨i, by omega⟩
      rw [← hv ⟨i, by omega⟩] at h'
      exact h'
    · intro h i
      rw [← hv i]
      exact h i.val (by have := i.isLt; omega)
  rw [hset, partitionLaw_preimage_columns p s _ (measurableSet_pathCylinder n v),
    huaPathMeasure_cylinder]
  have hzero : v 0 = x 0 := hv 0
  rw [hzero]
  congr 2
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  change transitionWeight p s (v i.castSucc.val) (v i.succ.val) = _
  rw [hv, hv]

end PadicHua
