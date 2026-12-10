module

public import LeanPadic.Singular.Strata
public import LeanPadic.Infinite.Action
public import Mathlib.Order.SuccPred.Archimedean

/-! Bounded monotone corner spectra stabilize coordinatewise. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical
namespace PadicHua

/-- A bounded increasing extended-integer sequence is eventually constant. -/
theorem monotone_exponent_eventually_constant (f : ℕ → Exponent) (hf : Monotone f)
    (hb : BddAbove (Set.range f)) : ∃ v : Exponent, ∀ᶠ n in atTop, f n = v := by
  obtain ⟨b, hb⟩ := hb
  cases b using WithBot.recBotCoe with
  | bot =>
    refine ⟨⊥, Eventually.of_forall (fun n => ?_)⟩
    exact le_bot_iff.mp (hb (Set.mem_range_self n))
  | coe b =>
    let S : Set ℤ := {z | ∃ n, f n = (z : Exponent)}
    by_cases hS : S.Nonempty
    · have hbound : BddAbove S := by
        refine ⟨b, ?_⟩
        rintro z ⟨n, hn⟩
        have h := hb (Set.mem_range_self n)
        rw [hn] at h
        exact_mod_cast h
      obtain ⟨v, hvS, hv⟩ := hbound.exists_isGreatest_of_nonempty hS
      obtain ⟨n, hn⟩ := hvS
      refine ⟨(v : Exponent), eventually_atTop.2 ⟨n, fun m hnm => ?_⟩⟩
      apply le_antisymm
      · cases hm : f m using WithBot.recBotCoe with
        | bot => exact bot_le
        | coe z => exact_mod_cast hv ⟨m, hm⟩
      · rw [← hn]
        exact hf hnm
    · refine ⟨⊥, Eventually.of_forall (fun n => ?_)⟩
      cases hn : f n using WithBot.recBotCoe with
      | bot => rfl
      | coe z => exact False.elim (hS ⟨z, n, hn⟩)

theorem monotone_exponent_tendsto (f : ℕ → Exponent) (hf : Monotone f)
    (hb : BddAbove (Set.range f)) : ∃ v : Exponent, Tendsto f atTop (𝓝 v) := by
  obtain ⟨v, hv⟩ := monotone_exponent_eventually_constant f hf hb
  exact ⟨v, tendsto_const_nhds.congr' (EventuallyEq.symm hv)⟩

private theorem constant_eq_of_eventually {f : ℕ → Exponent} {a b : Exponent}
    (ha : ∀ᶠ n in atTop, f n = a) (hb : ∀ᶠ n in atTop, f n = b) : a = b := by
  obtain ⟨n, hna, hnb⟩ := (ha.and hb).exists
  exact hna.symm.trans hnb

/-- Padded actual singular coordinates, including the empty corner. -/
def cornerExponent (p : ℕ) [Fact p.Prime] (Z : InfMat p) (j N : ℕ) : Exponent :=
  if h : j < N then (singularNumbers p N (corner p N Z)).val ⟨j, h⟩ else ⊥

variable (p : ℕ) [Fact p.Prime]

theorem antitone_cornerExponent (Z : InfMat p) (N : ℕ) :
    Antitone (fun j => cornerExponent p Z j N) := by
  intro i j hij
  dsimp only [cornerExponent]
  split_ifs with hj hi
  · exact (singularNumbers p N (corner p N Z)).property hij
  · omega
  · exact bot_le
  · exact le_refl _

/-- Generic deterministic regularity from monotonicity and a common integer bound. -/
theorem exists_cornerSpectrumConverges_of_monotone_bounded (Z : InfMat p)
    (hmono : ∀ j, Monotone (cornerExponent p Z j))
    (hbound : ∃ b : ℤ, ∀ j N, cornerExponent p Z j N ≤ (b : Exponent)) :
    ∃ k : Delta, CornerSpectrumConverges p Z k ∧
      ∀ j, ∀ᶠ N in atTop, cornerExponent p Z j N = k.val j := by
  obtain ⟨b, hb⟩ := hbound
  have hconst (j : ℕ) : ∃ v : Exponent, ∀ᶠ N in atTop, cornerExponent p Z j N = v :=
    monotone_exponent_eventually_constant _ (hmono j) ⟨b, by rintro _ ⟨N, rfl⟩; exact hb j N⟩
  choose k hk using hconst
  have hanti : Antitone k := by
    intro i j hij
    obtain ⟨N, hi, hj⟩ := ((hk i).and (hk j)).exists
    rw [← hi, ← hj]
    exact antitone_cornerExponent p Z N hij
  refine ⟨⟨k, hanti⟩, ?_, hk⟩
  refine ⟨fun N => singularNumbers p N (corner p N Z), fun N => singularNumbers_spec p N _, ?_⟩
  intro j
  exact tendsto_const_nhds.congr' (EventuallyEq.symm (hk j))

theorem measurable_cornerExponent (j N : ℕ) :
    Measurable (fun Z : InfMat p => cornerExponent p Z j N) := by
  unfold cornerExponent
  split_ifs
  · exact (measurable_pi_apply _).comp (measurable_subtype_coe.comp
      ((measurable_singularNumbers p N).comp (measurable_corner p N)))
  · exact measurable_const

/-- The locus where the actual padded spectra are monotone and uniformly bounded. -/
def boundedMonotoneCorners : Set (InfMat p) :=
  {Z | (∀ j, Monotone (cornerExponent p Z j)) ∧
    ∃ b : ℤ, ∀ j N, cornerExponent p Z j N ≤ (b : Exponent)}

theorem measurableSet_boundedMonotoneCorners : MeasurableSet (boundedMonotoneCorners p) := by
  unfold boundedMonotoneCorners
  apply MeasurableSet.inter
  · change MeasurableSet {Z : InfMat p | ∀ j, Monotone (cornerExponent p Z j)}
    simp only [Monotone, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iInter
    intro m
    apply MeasurableSet.iInter
    intro h
    exact measurableSet_le (measurable_cornerExponent p j n) (measurable_cornerExponent p j m)
  · change MeasurableSet {Z : InfMat p | ∃ b : ℤ, ∀ j N,
        cornerExponent p Z j N ≤ (b : Exponent)}
    simp only [Set.ofPred_exists, Set.ofPred_forall]
    apply MeasurableSet.iUnion
    intro b
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro N
    exact measurableSet_le (measurable_cornerExponent p j N) measurable_const

private theorem measurableSet_eventual_cornerExponent (j : ℕ) (v : Exponent) :
    MeasurableSet {Z : InfMat p | ∀ᶠ N in atTop, cornerExponent p Z j N = v} := by
  simp only [eventually_atTop, Set.ofPred_exists, Set.ofPred_forall]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro h
  exact measurableSet_eq_fun (measurable_cornerExponent p j m) measurable_const

/-- A proven corner-spectrum selector on the bounded monotone locus, bottom elsewhere. -/
def boundedCornerSpectrum (Z : InfMat p) : Delta :=
  if h : Z ∈ boundedMonotoneCorners p then
    (exists_cornerSpectrumConverges_of_monotone_bounded p Z h.1 h.2).choose
  else ⟨fun _ => ⊥, fun _ _ _ => le_refl _⟩

theorem boundedCornerSpectrum_spec {Z : InfMat p} (h : Z ∈ boundedMonotoneCorners p) :
    CornerSpectrumConverges p Z (boundedCornerSpectrum p Z) ∧
      ∀ j, ∀ᶠ N in atTop, cornerExponent p Z j N = (boundedCornerSpectrum p Z).val j := by
  unfold boundedCornerSpectrum
  rw [dite_eq_left h]
  exact (exists_cornerSpectrumConverges_of_monotone_bounded p Z h.1 h.2).choose_spec

theorem cornerSpectrumConverges_boundedCornerSpectrum (Z : InfMat p)
    (hmono : ∀ j, Monotone (cornerExponent p Z j))
    (hbound : ∃ b : ℤ, ∀ j N, cornerExponent p Z j N ≤ (b : Exponent)) :
    CornerSpectrumConverges p Z (boundedCornerSpectrum p Z) :=
  (boundedCornerSpectrum_spec p ⟨hmono, hbound⟩).1

theorem measurable_boundedCornerSpectrum : Measurable (boundedCornerSpectrum p) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro j
  apply measurable_to_countable'
  intro v
  have hset : {Z : InfMat p | (boundedCornerSpectrum p Z).val j = v} =
      (boundedMonotoneCorners p ∩ {Z | ∀ᶠ N in atTop, cornerExponent p Z j N = v}) ∪
      ((boundedMonotoneCorners p)ᶜ ∩ {Z | (⊥ : Exponent) = v}) := by
    ext Z
    by_cases h : Z ∈ boundedMonotoneCorners p
    · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, h, true_and,
        Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
      constructor
      · intro hv
        simpa [hv] using (boundedCornerSpectrum_spec p h).2 j
      · intro hv
        exact constant_eq_of_eventually ((boundedCornerSpectrum_spec p h).2 j) hv
    · simp [boundedCornerSpectrum, h]
  change MeasurableSet {Z : InfMat p | (boundedCornerSpectrum p Z).val j = v}
  rw [hset]
  apply MeasurableSet.union
  · exact (measurableSet_boundedMonotoneCorners p).inter
      (measurableSet_eventual_cornerExponent p j v)
  · apply (measurableSet_boundedMonotoneCorners p).compl.inter
    by_cases h : (⊥ : Exponent) = v <;> simp [h]

end PadicHua
