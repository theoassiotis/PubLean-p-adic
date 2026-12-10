module

public import LeanPadic.Singular.Strata

/-! The ordinary integer spectra are exactly the finite spectra without bottom.
This coding includes the empty spectrum. -/
@[expose] public section
noncomputable section
open scoped Classical
namespace PadicHua

theorem integerSpectrumParameter_injective {N : ℕ} :
    Function.Injective (integerSpectrumParameter (N := N)) := by
  intro k l h
  apply Subtype.ext
  funext j
  exact WithBot.coe_inj.mp (congrArg (fun x : DeltaN N => x.val j) h)

def integerSpectrumOfNoBottom {N : ℕ} (k : DeltaN N)
    (hk : ∀ j, k.val j ≠ ⊥) : IntegerSpectrum N :=
  ⟨fun j => (k.val j).unbot (hk j), fun _ _ hij =>
    (WithBot.unbot_le_unbot_iff _ _).mpr (k.property hij)⟩

@[simp] theorem integerSpectrumParameter_ofNoBottom {N : ℕ}
    (k : DeltaN N) (hk : ∀ j, k.val j ≠ ⊥) :
    integerSpectrumParameter (integerSpectrumOfNoBottom k hk) = k := by
  apply Subtype.ext
  funext j
  exact WithBot.coe_unbot _ _

theorem range_integerSpectrumParameter {N : ℕ} :
    Set.range (integerSpectrumParameter (N := N)) = {k | ∀ j, k.val j ≠ ⊥} := by
  ext k
  constructor
  · rintro ⟨l, rfl⟩ j
    exact WithBot.coe_ne_bot
  · intro hk
    exact ⟨integerSpectrumOfNoBottom k hk, integerSpectrumParameter_ofNoBottom k hk⟩

variable (p : ℕ) [Fact p.Prime]

theorem iUnion_integerSingularStrata (N : ℕ) :
    (⋃ k : IntegerSpectrum N,
      {Z : FinMat p N | singularWitness p Z (integerSpectrumParameter k)}) =
      {Z | Z.det ≠ 0} := by
  ext Z
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    apply (det_eq_zero_iff_bottom_of_singularWitness p Z _ hk).not.mpr
    simp [integerSpectrumParameter]
  · intro hZ
    have hk : ∀ j : Fin N, (singularNumbers p N Z).val j ≠ ⊥ := by
      intro j hj
      exact hZ ((det_eq_zero_iff_singularNumbers_bottom p N Z).mpr ⟨j, hj⟩)
    refine Set.mem_iUnion.mpr ⟨integerSpectrumOfNoBottom _ hk, ?_⟩
    rw [integerSpectrumParameter_ofNoBottom]
    exact singularNumbers_spec p N Z

theorem pairwiseDisjoint_integerSingularStrata (N : ℕ) :
    Pairwise (fun k l : IntegerSpectrum N =>
      Disjoint {Z : FinMat p N | singularWitness p Z (integerSpectrumParameter k)}
        {Z | singularWitness p Z (integerSpectrumParameter l)}) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro Z hk hl
  exact hkl (integerSpectrumParameter_injective (singularNumbers_unique p Z _ _ hk hl))

end PadicHua
