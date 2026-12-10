module

public import LeanPadic.FiniteHua.SignedCoding
public import LeanPadic.FiniteHua.PartitionSums

/-! Exact compatibility of finite spectral weights with the two partition cores. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

/-- The finite spectral weight is the product of positive and negative partition cores. -/
theorem finiteSingularWeight_eq_signedCore (s : ℝ) {N : ℕ} (k : IntegerSpectrum N) :
    finiteSingularWeight p s N k =
      (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
        (partitionCore p s (positiveSpectrumPartition k) *
          partitionCore p 0 (negativeSpectrumPartition k)) /
        qPochhammer (q p) (q p) (N - (partitionLength (positiveSpectrumPartition k) +
          partitionLength (negativeSpectrumPartition k))) := by
  rw [finiteSingularWeight_signed_factor]
  simp only [partitionCore, zero_mul, sub_zero, hallLittlewoodB]

/-- The preceding identity in the pair's actual partition coordinates. -/
theorem finiteSingularWeight_signedPair (s : ℝ) {N : ℕ} (lam : SignedPartitionPair N) :
    finiteSingularWeight p s N (signedPairIntegerSpectrum lam) =
      (huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
        (partitionCore p s lam.val.1 * partitionCore p 0 lam.val.2) /
        qPochhammer (q p) (q p) (N - (partitionLength lam.val.1 +
          partitionLength lam.val.2)) := by
  rw [finiteSingularWeight_eq_signedCore]
  simp only [positiveSpectrumPartition_signedPairIntegerSpectrum,
    negativeSpectrumPartition_signedPairIntegerSpectrum]

/-- Transport the exact spectral sum through the actual signed partition bijection. -/
theorem finiteSingularWeight_tsum_signedCore (s : ℝ) (N : ℕ) :
    (∑' k : IntegerSpectrum N, ENNReal.ofReal (finiteSingularWeight p s N k)) =
      ∑' lam : SignedPartitionPair N, ENNReal.ofReal
        ((huaConstant p s N * qPochhammer (q p) (q p) N ^ 2) *
          (partitionCore p s lam.val.1 * partitionCore p 0 lam.val.2) /
          qPochhammer (q p) (q p) (N - (partitionLength lam.val.1 +
            partitionLength lam.val.2))) := by
  rw [← (integerSpectrumSignedPairEquiv N).symm.tsum_eq]
  apply tsum_congr
  intro lam
  congr 1
  exact finiteSingularWeight_signedPair p s lam

end PadicHua
