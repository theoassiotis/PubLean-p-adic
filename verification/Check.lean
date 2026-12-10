module

import LeanPadic
import PadicComparator.Solution
import PadicComparator.Appendix.Solution
import LeanPadic.Draft.Statements

/-! Exact-type consumers of the proposition interfaces and production proofs. -/
open MeasureTheory
namespace PadicHua.ApprovedChecks

example (p : ℕ) [Fact p.Prime] : Draft.normConvention p := norm_diagEntry_coe p
example (p : ℕ) [Fact p.Prime] : Draft.additiveHaarNormalization p :=
  additiveHaarNormalization p
example (p : ℕ) [Fact p.Prime] : Draft.integerHaarCompatibility p :=
  integerHaarCompatibility p
example : Draft.partitionCoding := partition_coding
example : Draft.lemma32PartitionIdentity := lemma32_partition_identity
example (p : ℕ) [Fact p.Prime] : Draft.pochhammerConvergesPositive p :=
  fun _ hs => hua_pochhammer_converges_positive p hs
example (p : ℕ) [Fact p.Prime] : Draft.fulmanIdentification p :=
  fun s _ lam => partitionWeight_eq_fulmanWeight p s lam
example (p : ℕ) [Fact p.Prime] : Draft.gammaMatchesDefinition14 p :=
  gammaMatchesDefinition14 p
example (p : ℕ) [Fact p.Prime] : Draft.finiteHuaInvariant p :=
  fun s _ _ _ B C => finiteHua_map_finiteAction p s B C
example (p : ℕ) [Fact p.Prime] (s : ℝ) (hs : -1 < s) (x : ℕ) :
    (∑' y : ℕ, transitionWeight p s x y) = 1 := transitionWeight_tsum p hs x
example (p : ℕ) [Fact p.Prime] : Draft.markovNormalizations p :=
  fun _ hs => markov_normalizations p hs
example (p : ℕ) [Fact p.Prime] : Draft.singularNumbersExistUnique p :=
  singularNumbersExistUnique p
example (p : ℕ) [Fact p.Prime] : Draft.singularStrataMeasurable p :=
  singularStrataMeasurable p
example (p : ℕ) [Fact p.Prime] : Draft.finiteHuaFullRank p := finiteHuaFullRank p
example (p : ℕ) [Fact p.Prime] : Draft.partitionNormalization p :=
  fun _ hs => partition_normalization p hs
example (p : ℕ) [Fact p.Prime] (s : ℝ) (hs : -1 < s) :
    Draft.HasMarkovCylinderLaw p s (partitionLaw p s) := partitionLaw_cylinder p hs
example (p : ℕ) [Fact p.Prime] (s : ℝ) (hs : -1 < s) :
    IsProbabilityMeasure (partitionLaw p s) := partitionLaw_isProbabilityMeasure p hs
example (p : ℕ) [Fact p.Prime] : Draft.multiplicativeHaarNormalization p :=
  multiplicativeHaarNormalization p
example (p : ℕ) [Fact p.Prime] : Draft.hallLittlewoodIdentification p :=
  fun s _ lam => hallLittlewood_identification p s lam
example (p : ℕ) [Fact p.Prime] : Draft.multiplicativeHaarInvariant p :=
  multiplicativeHaarInvariant p
example (p : ℕ) [Fact p.Prime] : Draft.tailExponentIsLimit p := tailExponent_isLimit
example (p : ℕ) [Fact p.Prime] : Draft.ergodicSeriesConverges p :=
  ergodicSeries_converges p
example (p : ℕ) [Fact p.Prime] : Draft.ergodicLawMeasurable p :=
  ergodicLawMeasurable p
example (p : ℕ) [Fact p.Prime] : Draft.infiniteHuaInvariant p :=
  fun s μ _ hμ => infiniteHua_invariant p s μ hμ
example (p : ℕ) [Fact p.Prime] (s : ℝ) (hs : -1 < s) :
    IsProbabilityMeasure (finiteHua p s 1) := finiteHuaProbability_one p hs
example (p : ℕ) [Fact p.Prime] (s : ℝ) (hs : -1 < s) (k : IntegerSpectrum 1) :
    finiteHua p s 1 {Z | singularWitness p Z (integerSpectrumParameter k)} =
      ENNReal.ofReal (finiteSingularWeight p s 1 k) := finiteSingularLaw31_one p hs k
example (p : ℕ) [Fact p.Prime] (s : ℝ) (hs : -1 < s)
    (hcons : ∀ N : ℕ, 1 ≤ N →
      (finiteHua p s (N + 1)).map (nextCorner p N) = finiteHua p s N) :
    ∃! μ : Measure (InfMat p), IsInfiniteHua p s μ :=
  infiniteHua_existsUnique_of_consistency p hs hcons
example (p : ℕ) [Fact p.Prime] : Draft.finiteSingularLaw31 p :=
  fun _ hs N _ k => finiteSingularLaw31 p hs N k
example (p : ℕ) [Fact p.Prime] : Draft.finiteHuaProbability p := finiteHuaProbability p
example (p : ℕ) [Fact p.Prime] : Draft.finiteHuaConsistency p := finiteHuaConsistency p
example (p : ℕ) [Fact p.Prime] : Draft.infiniteHuaExistsUnique p := infiniteHuaExistsUnique p
example (p : ℕ) [Fact p.Prime] (k : Delta) : IsErgodic p (ergodicLaw p k) :=
  ergodicLaw_isErgodic p k

#print axioms PadicHua.lemma32_partition_identity
#print axioms PadicHua.partition_coding
#print axioms PadicHua.norm_diagEntry_coe
#print axioms PadicHua.additiveHaarNormalization
#print axioms PadicHua.integerHaarCompatibility
#print axioms PadicHua.noiseLaw_isProbabilityMeasure
#print axioms PadicHua.hua_pochhammer_converges_positive
#print axioms PadicHua.partitionWeight_eq_fulmanWeight
#print axioms PadicHua.matrixHaar_map_finiteAction
#print axioms PadicHua.finiteColumnLength_eventually_eq
#print axioms PadicHua.finitePositiveMultiplicity_eventually_eq
#print axioms PadicHua.gammaMatchesDefinition14
#print axioms PadicHua.finiteHua_map_finiteAction
#print axioms PadicHua.markov_path_weight_eq_partitionWeight
#print axioms PadicHua.integerSpectrum_hua_exponent
#print axioms PadicHua.transitionWeight_tsum
#print axioms PadicHua.singularNumbersExistUnique_zero
#print axioms PadicHua.singularNumbersExistUnique_one
#print axioms PadicHua.exists_integral_scaling
#print axioms PadicHua.initialWeight_tsum
#print axioms PadicHua.markov_normalizations
#print axioms PadicHua.initialMeasure_isProbabilityMeasure
#print axioms PadicHua.huaMarkovKernel_isMarkov
#print axioms PadicHua.spectrum_eq_of_energy_eq
#print axioms PadicHua.singularNumbersExistUnique
#print axioms PadicHua.singularNumbers
#print axioms PadicHua.measurable_singularNumbers
#print axioms PadicHua.det_eq_zero_iff_singularNumbers_bottom
#print axioms PadicHua.matrixHaar_det_zero
#print axioms PadicHua.finiteHuaFullRank
#print axioms PadicHua.huaPathMeasure_eventually_zero
#print axioms PadicHua.partition_normalization
#print axioms PadicHua.partitionLaw_isProbabilityMeasure
#print axioms PadicHua.partitionLaw_cylinder
#print axioms PadicHua.multiplicativeHaarNormalization
#print axioms PadicHua.hallLittlewood_identification
#print axioms PadicHua.explicitDecomposition_isProbabilityMeasure
#print axioms PadicHua.explicitDecomposition_support
#print axioms PadicHua.explicitDecomposition_singleton
#print axioms PadicHua.scalarHaar_map_mul
#print axioms PadicHua.matrixHaar_map_mul_left
#print axioms PadicHua.multiplicativeHaarInvariant
#print axioms PadicHua.tailExponent_isLimit
#print axioms PadicHua.ergodicSeries_converges
#print axioms PadicHua.ergodicLawMeasurable
#print axioms PadicHua.ergodicLaw_isProbabilityMeasure
#print axioms PadicHua.measure_eq_of_corner_eq
#print axioms PadicHua.infiniteHua_unique
#print axioms PadicHua.infiniteHua_invariant
#print axioms PadicHua.gamma_integerSpectrum
#print axioms PadicHua.finiteHua_singularStratum
#print axioms PadicHua.singularNumbers_law_bottom
#print axioms PadicHua.continuous_huaDensity
#print axioms PadicHua.finiteHua_sigmaFinite
#print axioms PadicHua.finiteHua_null_iff
#print axioms PadicHua.finiteHuaProbability_one
#print axioms PadicHua.finiteSingularLaw31_one
#print axioms PadicHua.negative_markov_path_product
#print axioms PadicHua.integerSpectrum_negative_path_product
#print axioms PadicHua.matrixHaar_singularStratum_constant
#print axioms PadicHua.finiteSingularLaw31_constant
#print axioms PadicHua.mem_diagonalConjugationStabilizer_iff
#print axioms PadicHua.diagonalConjugationStabilizer_finiteIndex
#print axioms PadicHua.diagonalConjugationStabilizer_index_eq_card_div
#print axioms PadicHua.integralGLReductionHom_surjective
#print axioms PadicHua.matrixHaar_singularStratum_eq_index
#print axioms PadicHua.finiteSingularLaw31_of_additive_volume
#print axioms PadicHua.ergodicKernel_isMarkov
#print axioms PadicHua.isDecomposition_iff_bind
#print axioms PadicHua.isDecomposition_iff_boundedBorel
#print axioms PadicHua.isDecomposition_integral
#print axioms PadicHua.ergodicLaw_bottom_isErgodic
#print axioms PadicHua.exists_square_law_limit
#print axioms PadicHua.infiniteHua_existsUnique_of_finite_probability_consistency
#print axioms PadicHua.finiteHua_probability_of_consistency
#print axioms PadicHua.infiniteHua_existsUnique_of_consistency
#print axioms PadicHua.sum_stabilizer_depths
#print axioms PadicHua.matrixHaar_singularStratum_eq_index_explicit
#print axioms PadicHua.finiteSingularLaw31_of_stabilizer_index
#print axioms PadicHua.card_parabolicMatrix
#print axioms PadicHua.normalized_card_spectrumBlockUnits
#print axioms PadicHua.card_residueDivisibilitySubgroup
#print axioms PadicHua.card_constrainedResidueMatrix_pow
#print axioms PadicHua.reduction_stabilizer_image_card
#print axioms PadicHua.diagonalStabilizer_index_eq_explicit_card_div
#print axioms PadicHua.card_primePower_residue_fiber
#print axioms PadicHua.primePowerResidueHom_matrix_isUnit_iff
#print axioms PadicHua.constrainedResidueReductionHom_surjective
#print axioms PadicHua.card_constrainedResidueReductionHom_ker
#print axioms PadicHua.card_spectrumConstrainedUnits
#print axioms PadicHua.normalized_spectrumConstrainedUnits
#print axioms PadicHua.normalized_card_GL_primePower
#print axioms PadicHua.diagonalStabilizer_index_real
#print axioms PadicHua.finiteSingularLaw31
#print axioms PadicHua.finiteHua_univ_eq_tsum_weights
#print axioms PadicHua.integerSpectrumSignedPairEquiv
#print axioms PadicHua.qChuVandermonde_finiteHua
#print axioms PadicHua.finiteInitialWeight_sum
#print axioms PadicHua.finiteSingularWeight_tsum_ofReal
#print axioms PadicHua.finiteHuaProbability
#print axioms PadicHua.finiteHua_singular_event_tsum
#print axioms PadicHua.finiteHua_positiveColumn_cylinder
#print axioms PadicHua.finiteHua_map_firstPositiveColumn
#print axioms PadicHua.tendsto_finitePositiveInitialMeasure
#print axioms PadicHua.finiteHua_firstPositiveColumn_tight
#print axioms PadicHua.finiteHuaConsistency
#print axioms PadicHua.infiniteHuaExistsUnique
#print axioms PadicHua.infiniteHuaMeasure_spec
#print axioms PadicHua.infiniteHuaMeasure_isInvariant
#print axioms PadicHua.exists_supported_rectangular_diagonal_decomposition
#print axioms PadicHua.radial_lintegral_eq
#print axioms PadicHua.vectorHaar_map_integralMulVec
#print axioms PadicHua.cornerFiber_lintegral_huaDensity
#print axioms PadicHua.ergodicLaw_isInvariant
#print axioms PadicHua.ergodicLaw_isErgodic
#print axioms PadicHua.gamma_add_integral
#print axioms PadicHua.ae_eventually_unit_XY_frames
#print axioms PadicHua.gamma_integral_frame_diagonal
#print axioms PadicHua.infiniteHua_regularMap_support

example (p : ℕ) [Fact p.Prime] : Function.Injective (ergodicLaw p) :=
  ergodicLaw_injective p

example (p : ℕ) [Fact p.Prime] {s : ℝ} (hs : -1 < s)
    (μ : Measure (InfMat p)) (hμ : IsInfiniteHua p s μ) :
    μ.map (boundedCornerSpectrum p) = explicitDecomposition p s :=
  infiniteHua_map_boundedCornerSpectrum p hs μ hμ

example (p : ℕ) [Fact p.Prime] (μ : Measure (InfMat p)) (ν ν' : Measure Delta)
    (hν : IsDecomposition p μ ν) (hν' : IsDecomposition p μ ν') : ν = ν' :=
  isDecomposition_unique p μ ν ν' hν hν'

#print axioms PadicHua.spectrumTailCount_le_rank_of_add
#print axioms PadicHua.spectrumTailCount_submatrix_le
#print axioms PadicHua.singularNumbers_corner_coordinate_monotone
#print axioms PadicHua.exists_integralGL_completion
#print axioms PadicHua.rankOneNoiseRectangle_uniform_event_limit
#print axioms PadicHua.ae_eventually_positiveSpectrum_tailCount
#print axioms PadicHua.ae_all_eventually_spectrumTailCount_eq_threshold_of_tail_le
#print axioms PadicHua.ae_all_eventually_spectrumTailCount_ge_finite_tail
#print axioms PadicHua.randomEntry_cornerSpectrumConverges
#print axioms PadicHua.ae_boundedCornerSpectrum_randomEntry_eq
#print axioms PadicHua.ergodicLaw_map_boundedCornerSpectrum
#print axioms PadicHua.ergodicLaw_injective
#print axioms PadicHua.finitePositiveReweight_le_bound
#print axioms PadicHua.finiteHua_spectrumTail_tight
#print axioms PadicHua.infiniteHua_ae_bounded_spectrum
#print axioms PadicHua.monotone_exponent_eventually_constant
#print axioms PadicHua.measurable_boundedCornerSpectrum
#print axioms PadicHua.infiniteHua_regularMap_eq_explicitDecomposition
#print axioms PadicHua.infiniteHua_ae_cornerSpectrumConverges
#print axioms PadicHua.infiniteHua_map_boundedCornerSpectrum
#print axioms PadicHua.infiniteHuaMeasure_map_boundedCornerSpectrum
#print axioms PadicHua.ergodicLaw_bind_map_boundedCornerSpectrum
#print axioms PadicHua.isDecomposition_unique
#print axioms PadicHua.infiniteHua_decomposition_eq_explicitDecomposition

#print axioms PadicHua.addHaar_absorbs_probability
#print axioms PadicHua.rankOneRectangleLaw_add_independent_uniform_event_limit

example (p : ℕ) [Fact p.Prime] : Draft.decompositionExistsUnique p :=
  decompositionExistsUnique p

example (p : ℕ) [Fact p.Prime] : Draft.theorem18 p := theorem18 p

#print axioms PadicHua.compactGLHaar_map_val
#print axioms PadicHua.compactGLHaar_map_firstRows
#print axioms PadicHua.compactGLHaar_firstRows_uniform_event_limit
#print axioms PadicHua.finiteInvariant_orbital_disintegration
#print axioms PadicHua.finiteHua_orbital_disintegration
#print axioms PadicHua.projectedFiniteOrbitalMeasure_iid_uniform_event_limit
#print axioms PadicHua.finiteIidSpectrumCornerLaw_partition_uniform_event_limit
#print axioms PadicHua.tendsto_projectedFiniteOrbitalMeasure_of_partition_corner_convergence
#print axioms PadicHua.isDecomposition_of_projectedOrbital_tendsto
#print axioms PadicHua.infiniteHua_isDecomposition
#print axioms PadicHua.decompositionExistsUnique
#print axioms PadicHua.theorem18
#print axioms PadicHua.boundedCornerSpectrum_action
#print axioms PadicHua.isErgodic_exists_spectrum_dirac
#print axioms PadicHua.tendsto_ergodicLaw_of_tail_bot
#print axioms PadicHua.tendsto_probabilityMeasure_of_corner_tendsto_of_common_compact
#print axioms PadicHua.continuous_ergodicLaw

example (p : ℕ) [Fact p.Prime] : Draft.classification p := classification p

example (p : ℕ) [Fact p.Prime] : Draft.invariantDecompositionExistsUnique p :=
  invariantDecompositionExistsUnique p

example (p : ℕ) [Fact p.Prime] : Draft.asymptoticDecomposition p := by
  intro μ hprob hinv
  let : IsProbabilityMeasure μ := hprob
  exact invariant_asymptoticDecomposition p μ hinv

#print axioms PadicHua.exists_uniform_scalar_orbital_tail_lower_bound
#print axioms PadicHua.invariant_ae_bounded_spectrum
#print axioms PadicHua.invariant_asymptoticDecomposition
#print axioms PadicHua.tendsto_projectedFiniteOrbitalMeasure_of_corner_convergence
#print axioms PadicHua.invariant_isDecomposition
#print axioms PadicHua.invariantDecompositionExistsUnique
#print axioms PadicHua.isCompact_parameterTopSublevel
#print axioms PadicHua.exists_eventually_parameterTop_le_of_tendsto_probabilityMeasure
#print axioms PadicHua.isClosedEmbedding_ergodicLaw
#print axioms PadicHua.classification
#print axioms PadicHua.ergodicClassificationHomeomorph
#print axioms PadicHua.regularMatrices_eq_boundedMonotoneCorners
#print axioms PadicHua.measurableSet_regularMatrices
#print axioms PadicHua.regularSpectrum_spec
#print axioms PadicHua.tendsto_paddedFiniteOrbitalMeasure
#print axioms PadicHua.tendsto_paddedFiniteOrbitalMeasure_iff

#print axioms PadicHua.invariant_ae_tendsto_orbitalApproximation
#print axioms PadicHua.isErgodic_ae_tendsto_orbitalApproximation
#print axioms PadicHua.isErgodic_iff_isIndecomposable
#print axioms PadicHua.finiteHua_negativeColumn_cylinder
#print axioms PadicHua.finiteHua_jointColumn_cylinder

end PadicHua.ApprovedChecks

#print axioms PadicHua.ComparatorTargets.normConvention
#print axioms PadicHua.ComparatorTargets.additiveHaarNormalization
#print axioms PadicHua.ComparatorTargets.integerHaarCompatibility
#print axioms PadicHua.ComparatorTargets.multiplicativeHaarNormalization
#print axioms PadicHua.ComparatorTargets.multiplicativeHaarInvariant
#print axioms PadicHua.ComparatorTargets.tailExponentIsLimit
#print axioms PadicHua.ComparatorTargets.pochhammerConvergesPositive
#print axioms PadicHua.ComparatorTargets.partitionCoding
#print axioms PadicHua.ComparatorTargets.singularNumbersExistUnique
#print axioms PadicHua.ComparatorTargets.gammaMatchesDefinition14
#print axioms PadicHua.ComparatorTargets.finiteHuaProbability
#print axioms PadicHua.ComparatorTargets.finiteHuaFullRank
#print axioms PadicHua.ComparatorTargets.finiteHuaInvariant
#print axioms PadicHua.ComparatorTargets.singularStrataMeasurable
#print axioms PadicHua.ComparatorTargets.finiteSingularLaw31
#print axioms PadicHua.ComparatorTargets.finiteHuaConsistency
#print axioms PadicHua.ComparatorTargets.infiniteHuaExistsUnique
#print axioms PadicHua.ComparatorTargets.infiniteHuaInvariant
#print axioms PadicHua.ComparatorTargets.ergodicSeriesConverges
#print axioms PadicHua.ComparatorTargets.ergodicLawMeasurable
#print axioms PadicHua.ComparatorTargets.classification
#print axioms PadicHua.ComparatorTargets.decompositionExistsUnique
#print axioms PadicHua.ComparatorTargets.invariantDecompositionExistsUnique
#print axioms PadicHua.ComparatorTargets.asymptoticDecomposition
#print axioms PadicHua.ComparatorTargets.markovNormalizations
#print axioms PadicHua.ComparatorTargets.markovCylinderLaw
#print axioms PadicHua.ComparatorTargets.partitionNormalization
#print axioms PadicHua.ComparatorTargets.theorem18
#print axioms PadicHua.ComparatorTargets.fulmanIdentification
#print axioms PadicHua.ComparatorTargets.hallLittlewoodIdentification
#print axioms PadicHua.ComparatorTargets.lemma32PartitionIdentity
#print axioms PadicHua.ComparatorTargets.bottomSpectrumNull
#print axioms PadicHua.ComparatorTargets.signedSpectrumWeight
#print axioms PadicHua.ComparatorTargets.jointFiniteHistories
#print axioms PadicHua.ComparatorTargets.nonnegativeStartFactor
#print axioms PadicHua.ComparatorTargets.nonpositiveStartFactor
#print axioms PadicHua.ComparatorTargets.positiveColumnsStable
#print axioms PadicHua.ComparatorTargets.positiveMultiplicitiesStable
#print axioms PadicHua.ComparatorTargets.fixedOrbitalLimit
#print axioms PadicHua.ComparatorTargets.regularSupport
#print axioms PadicHua.ComparatorTargets.limitingSpectrumPushforward
#print axioms PadicHua.ComparatorTargets.check_integerSpectrum_positive_weighted_multiplicity
#print axioms PadicHua.ComparatorTargets.check_integerSpectrum_negative_weighted_multiplicity
#print axioms PadicHua.ComparatorTargets.check_integerSpectrum_positive_mass_signed
#print axioms PadicHua.ComparatorTargets.positiveCountWeakLimit
#print axioms PadicHua.ComparatorTargets.indecomposability
