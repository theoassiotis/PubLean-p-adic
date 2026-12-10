module

public import LeanPadic.Definitions
public import Mathlib.Order.Interval.Finset.Fin

/-! Finite exponent bookkeeping for the Macdonald stabilizer-index count. -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace PadicHua

theorem sum_pairwise_gaps {N : ℕ} (v : Fin N → ℤ) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then v i - v j else 0) =
      ∑ i : Fin N, ((N : ℤ) - 2 * i.val - 1) * v i := by
  have hsplit (i j : Fin N) :
      (if i < j then v i - v j else 0) =
        (if i < j then v i else 0) - (if i < j then v j else 0) := by
    split_ifs <;> simp
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hpos : (∑ i : Fin N, ∑ j : Fin N, if i < j then v i else 0) =
      ∑ i : Fin N, ((N - 1 - i.val : ℕ) : ℤ) * v i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  have hneg : (∑ i : Fin N, ∑ j : Fin N, if i < j then v j else 0) =
      ∑ j : Fin N, (j.val : ℤ) * v j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rw [hpos, hneg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : 1 + i.val ≤ N := by have := i.isLt; omega
  have hcast : ((N - 1 - i.val : ℕ) : ℤ) = (N : ℤ) - 1 - i.val := by omega
  rw [hcast]
  ring

/-- The sum of literal divisibility depths is precisely the source index exponent. -/
theorem sum_stabilizer_depths {N : ℕ} (k : IntegerSpectrum N) :
    (∑ i : Fin N, ∑ j : Fin N, ((k.val j - k.val i).toNat : ℤ)) =
      ∑ i : Fin N, ((N : ℤ) - 2 * i.val - 1) * k.val i := by
  have hdepth (i j : Fin N) : ((k.val j - k.val i).toNat : ℤ) =
      if j < i then k.val j - k.val i else 0 := by
    by_cases hji : j < i
    · rw [ite_eq_left hji, Int.toNat_of_nonneg (sub_nonneg.mpr (k.property hji.le))]
    · have hij : i ≤ j := le_of_not_gt hji
      rw [ite_eq_right hji, Int.toNat_eq_zero.mpr (sub_nonpos.mpr (k.property hij))]
      rfl
  simp_rw [hdepth]
  rw [Finset.sum_comm]
  exact sum_pairwise_gaps k.val

end PadicHua
