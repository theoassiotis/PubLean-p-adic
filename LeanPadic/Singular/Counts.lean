module

public import LeanPadic.Definitions
public import Mathlib.Data.Fintype.Fin

/-! Clipped exponent energies determine an antitone finite singular spectrum,
including bottom entries. These are combinatorial helpers for the uniqueness
part of Lemma 1.3 in arXiv:2009.04762v2. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace PadicHua

/-- The contribution to the scaled minor-max exponent above integer threshold `m`. -/
def clippedExponent (m : ℤ) : Exponent → ℕ
  | ⊥ => 0
  | (z : ℤ) => (z - m).toNat

/-- Sum of all finite exponents clipped above an integer threshold. -/
def spectrumEnergy {N : ℕ} (k : DeltaN N) (m : ℤ) : ℕ :=
  ∑ j : Fin N, clippedExponent m (k.val j)

/-- Number of entries strictly above an integer threshold. -/
def spectrumTailCount {N : ℕ} (k : DeltaN N) (m : ℤ) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => (m : Exponent) < k.val j)).card

/-- Increasing the threshold subtracts one exactly at entries above it. -/
theorem clippedExponent_succ (m : ℤ) (z : Exponent) :
    clippedExponent m z = clippedExponent (m + 1) z +
      if (m : Exponent) < z then 1 else 0 := by
  cases z using WithBot.recBotCoe with
  | bot => simp [clippedExponent]
  | coe z =>
    simp only [clippedExponent, WithBot.coe_lt_coe]
    split_ifs <;> omega

/-- Discrete first differences of the energy recover every tail count. -/
theorem spectrumEnergy_succ {N : ℕ} (k : DeltaN N) (m : ℤ) :
    spectrumEnergy k m = spectrumEnergy k (m + 1) + spectrumTailCount k m := by
  unfold spectrumEnergy
  simp_rw [clippedExponent_succ m, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  simp [spectrumTailCount]

/-- Equal clipped energies have equal integer-threshold tail counts. -/
theorem spectrumTailCount_eq_of_energy_eq {N : ℕ} {k l : DeltaN N}
    (h : ∀ m : ℤ, spectrumEnergy k m = spectrumEnergy l m) (m : ℤ) :
    spectrumTailCount k m = spectrumTailCount l m := by
  have hk := spectrumEnergy_succ k m
  have hl := spectrumEnergy_succ l m
  rw [h m, h (m + 1)] at hk
  omega

/-- In a sorted tuple, a coordinate lies above a threshold exactly when the
number of entries above that threshold exceeds its zero-based index. -/
theorem index_lt_spectrumTailCount_iff {N : ℕ} (k : DeltaN N) (m : ℤ) (j : Fin N) :
    j.val < spectrumTailCount k m ↔ (m : Exponent) < k.val j := by
  apply Fin.lt_card_filter_univ_iff_apply_of_imp
  intro a b hba ha
  exact ha.trans_le (k.property hba)

private theorem exponent_eq_of_integer_cuts (x y : Exponent)
    (h : ∀ m : ℤ, ((m : Exponent) < x ↔ (m : Exponent) < y)) : x = y := by
  cases x using WithBot.recBotCoe with
  | bot =>
    cases y using WithBot.recBotCoe with
    | bot => rfl
    | coe y =>
      have hy := h (y - 1)
      simp only [not_lt_bot, WithBot.coe_lt_coe, false_iff] at hy
      omega
  | coe x =>
    cases y using WithBot.recBotCoe with
    | bot =>
      have hx := h (x - 1)
      simp only [not_lt_bot, WithBot.coe_lt_coe, iff_false] at hx
      omega
    | coe y =>
      have hx := h x
      have hy := h y
      simp only [WithBot.coe_lt_coe] at hx hy
      have heq : x = y := by omega
      exact congrArg (fun z : ℤ => (z : Exponent)) heq

/-- All clipped energies together uniquely determine a sorted finite spectrum.
This includes zero-dimensional tuples and arbitrary bottom entries. -/
theorem spectrum_eq_of_energy_eq {N : ℕ} {k l : DeltaN N}
    (h : ∀ m : ℤ, spectrumEnergy k m = spectrumEnergy l m) : k = l := by
  apply Subtype.ext
  funext j
  apply exponent_eq_of_integer_cuts
  intro m
  rw [← index_lt_spectrumTailCount_iff k m j, ← index_lt_spectrumTailCount_iff l m j,
    spectrumTailCount_eq_of_energy_eq h m]

end PadicHua
