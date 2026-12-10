module

public import LeanPadic.Partition.Coding
public import Mathlib.Topology.Order.WithTop

/-! Stability of positive finite-spectrum counts, the discrete-topology argument
of Lemma 3.10 in arXiv:2009.04762v2, printed pages 17–18. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Classical

namespace PadicHua

/-- A finite spectrum extended by bottom solely to compare fixed coordinates. -/
def paddedFiniteSpectrum {N : ℕ} (k : DeltaN N) (j : ℕ) : Exponent :=
  if hj : j < N then k.val ⟨j, hj⟩ else ⊥

/-- Positive tail count of a finite spectrum: the paper's `X_{i+1}`. -/
def finiteColumnLength {N : ℕ} (k : DeltaN N) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => (((i + 1 : ℕ) : ℤ) : Exponent) ≤ k.val j)).card

/-- Positive multiplicity of a finite spectrum: the paper's `l_{i+1}`. -/
def finitePositiveMultiplicity {N : ℕ} (k : DeltaN N) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => k.val j = (((i + 1 : ℕ) : ℤ) : Exponent))).card

/-- Finite integer points are isolated in the genuine order topology on `WithBot ℤ`. -/
private theorem eventually_eq_of_tendsto_exponent {f : ℕ → Exponent} (z : ℤ)
    (hf : Tendsto f atTop (𝓝 (z : Exponent))) :
    ∀ᶠ N in atTop, f N = (z : Exponent) := by
  rw [WithBot.nhds_coe, nhds_discrete, Filter.map_pure] at hf
  exact Filter.tendsto_pure.mp hf

/-- A finite initial block of converging coordinates eventually agrees exactly. -/
theorem finite_spectrum_prefix_stable (κ : (N : ℕ) → DeltaN N) (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) (m : ℕ) :
    ∀ᶠ N in atTop, m < N ∧
      ∀ j : ℕ, j ≤ m → paddedFiniteSpectrum (κ N) j = (partitionParameter lam).val j := by
  have heq (j : ℕ) : ∀ᶠ N in atTop,
      paddedFiniteSpectrum (κ N) j = (partitionParameter lam).val j :=
    eventually_eq_of_tendsto_exponent (lam.val j : ℤ) (hκ j)
  have hfin : ∀ᶠ N in atTop, ∀ j ∈ Finset.range (m + 1),
      paddedFiniteSpectrum (κ N) j = (partitionParameter lam).val j :=
    (Filter.eventually_all_finset _).mpr (fun j hj => heq j)
  filter_upwards [eventually_gt_atTop m, hfin] with N hN hfinN
  exact ⟨hN, fun j hj => hfinN j (Finset.mem_range.mpr (by omega))⟩

/-- Once the finite positive prefix and its following zero coordinate agree,
every statistic supported on positive exponents has the same finite count. -/
private theorem finite_count_eq_of_prefix {N : ℕ} (k : DeltaN N) (lam : Partition)
    (hN : partitionLength lam < N)
    (hprefix : ∀ j : ℕ, j ≤ partitionLength lam →
      paddedFiniteSpectrum k j = (partitionParameter lam).val j)
    (P : Exponent → Prop) [DecidablePred P]
    (hP : ∀ x : Exponent, P x → 0 < x) :
    (Finset.univ.filter (fun j : Fin N => P (k.val j))).card =
      ((Finset.range (partitionLength lam)).filter
        (fun j => P ((partitionParameter lam).val j))).card := by
  have hp (j : Fin N) (hj : j.val ≤ partitionLength lam) :
      k.val j = (partitionParameter lam).val j.val := by
    simpa only [paddedFiniteSpectrum, dite_eq_left j.isLt] using hprefix j.val hj
  have hz : k.val ⟨partitionLength lam, hN⟩ = 0 := by
    have h := hp ⟨partitionLength lam, hN⟩ le_rfl
    change k.val ⟨partitionLength lam, hN⟩ =
      ((lam.val (partitionLength lam) : ℤ) : Exponent) at h
    simpa only [partition_zero_of_length_le lam _ le_rfl, Int.natCast_zero,
      WithBot.coe_zero] using h
  have hiff (j : Fin N) :
      P (k.val j) ↔ j.val < partitionLength lam ∧
        P ((partitionParameter lam).val j.val) := by
    by_cases hj : j.val < partitionLength lam
    · rw [hp j (Nat.le_of_lt hj)]
      simp only [hj, true_and]
    · have hle : k.val j ≤ 0 := by
        calc
          k.val j ≤ k.val ⟨partitionLength lam, hN⟩ :=
            k.property (show (⟨partitionLength lam, hN⟩ : Fin N) ≤ j from
              Nat.le_of_not_gt hj)
          _ = 0 := hz
      have hn : ¬ P (k.val j) := fun h => (not_lt_of_ge hle) (hP _ h)
      simp only [hj, hn, false_and]
  apply Finset.card_bij (fun j hj => j.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simpa only [Finset.mem_filter, Finset.mem_range] using (hiff j).mp hj
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    let jf : Fin N := ⟨j, hj.1.trans hN⟩
    refine ⟨jf, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hiff jf).mpr hj

/-- Lemma 3.10: all positive column counts stabilize simultaneously. -/
theorem finiteColumnLength_eventually_eq (κ : (N : ℕ) → DeltaN N) (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) :
    ∀ᶠ N in atTop, ∀ i : ℕ, finiteColumnLength (κ N) i = columnLength lam i := by
  filter_upwards [finite_spectrum_prefix_stable κ lam hκ (partitionLength lam)] with N hN
  intro i
  have h := finite_count_eq_of_prefix (κ N) lam hN.1 hN.2
    (fun x => (((i + 1 : ℕ) : ℤ) : Exponent) ≤ x) (by
      intro x hx
      have hi : (0 : Exponent) < (((i + 1 : ℕ) : ℤ) : Exponent) := by
        apply WithBot.coe_lt_coe.mpr
        exact_mod_cast Nat.succ_pos i
      exact hi.trans_le hx)
  change (Finset.univ.filter (fun j =>
    (((i + 1 : ℕ) : ℤ) : Exponent) ≤ (κ N).val j)).card = _
  apply h.trans
  unfold columnLength
  congr 1
  apply Finset.filter_congr
  intro j hj
  change (((i + 1 : ℕ) : ℤ) : Exponent) ≤ ((lam.val j : ℤ) : Exponent) ↔
    i + 1 ≤ lam.val j
  rw [WithBot.coe_le_coe]
  exact_mod_cast Iff.rfl

/-- Lemma 3.10: all strictly positive multiplicities stabilize simultaneously. -/
theorem finitePositiveMultiplicity_eventually_eq (κ : (N : ℕ) → DeltaN N)
    (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) :
    ∀ᶠ N in atTop, ∀ i : ℕ,
      finitePositiveMultiplicity (κ N) i = multiplicity lam (i + 1) := by
  filter_upwards [finite_spectrum_prefix_stable κ lam hκ (partitionLength lam)] with N hN
  intro i
  have h := finite_count_eq_of_prefix (κ N) lam hN.1 hN.2
    (fun x => x = (((i + 1 : ℕ) : ℤ) : Exponent)) (by
      intro x hx
      rw [hx]
      apply WithBot.coe_lt_coe.mpr
      exact_mod_cast Nat.succ_pos i)
  change (Finset.univ.filter (fun j =>
    (κ N).val j = (((i + 1 : ℕ) : ℤ) : Exponent))).card = _
  apply h.trans
  unfold multiplicity
  congr 1
  apply Finset.filter_congr
  intro j hj
  change ((lam.val j : ℤ) : Exponent) = (((i + 1 : ℕ) : ℤ) : Exponent) ↔
    lam.val j = i + 1
  rw [WithBot.coe_eq_coe]
  exact_mod_cast Iff.rfl

/-- Coordinatewise tail-count convergence in Lemma 3.10. -/
theorem tendsto_finiteColumnLength (κ : (N : ℕ) → DeltaN N) (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) (i : ℕ) :
    Tendsto (fun N => finiteColumnLength (κ N) i) atTop (𝓝 (columnLength lam i)) := by
  apply tendsto_const_nhds.congr'
  exact (finiteColumnLength_eventually_eq κ lam hκ).mono (fun N hN => (hN i).symm)

/-- Coordinatewise positive-multiplicity convergence in Lemma 3.10. -/
theorem tendsto_finitePositiveMultiplicity (κ : (N : ℕ) → DeltaN N) (lam : Partition)
    (hκ : ∀ j : ℕ, Tendsto (fun N => paddedFiniteSpectrum (κ N) j)
      atTop (𝓝 ((partitionParameter lam).val j))) (i : ℕ) :
    Tendsto (fun N => finitePositiveMultiplicity (κ N) i) atTop
      (𝓝 (multiplicity lam (i + 1))) := by
  apply tendsto_const_nhds.congr'
  exact (finitePositiveMultiplicity_eventually_eq κ lam hκ).mono
    (fun N hN => (hN i).symm)

end PadicHua
