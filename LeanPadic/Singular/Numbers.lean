module

public import LeanPadic.Singular.NormalForm
public import LeanPadic.Singular.Uniqueness

/-! The actual singular-number map is selected only after the complete
existence and uniqueness theorem, Lemma 1.3 of arXiv:2009.04762v2. -/
@[expose] public section
noncomputable section

namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- Lemma 1.3, including singular matrices and dimension zero. -/
theorem singularNumbersExistUnique (N : ℕ) (Z : FinMat p N) :
    ∃! k : DeltaN N, singularWitness p Z k := by
  obtain ⟨k, hk⟩ := singularNumbersExist p Z
  exact ⟨k, hk, fun l hl => singularNumbers_unique p Z l k hl hk⟩

def singularNumbers (N : ℕ) (Z : FinMat p N) : DeltaN N :=
  Classical.choose (singularNumbersExistUnique p N Z)

theorem singularNumbers_spec (N : ℕ) (Z : FinMat p N) :
    singularWitness p Z (singularNumbers p N Z) :=
  (Classical.choose_spec (singularNumbersExistUnique p N Z)).1

theorem singularNumbers_eq_of_witness {N : ℕ} (Z : FinMat p N) (k : DeltaN N)
    (hk : singularWitness p Z k) : singularNumbers p N Z = k :=
  singularNumbers_unique p Z _ k (singularNumbers_spec p N Z) hk

end PadicHua
