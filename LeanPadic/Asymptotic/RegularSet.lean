module

public import LeanPadic.Asymptotic.MonotoneLimit
public import LeanPadic.Singular.Interlacing
public import LeanPadic.Infinite.PartitionOrbitalLimit

/-! The source regular-matrix locus is Borel, and the proved selector agrees
with every relational limit there, including on null exceptional sets. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace PadicHua
variable (p : ℕ) [Fact p.Prime]

theorem CornerSpectrumConverges.unique {Z : InfMat p} {k l : Delta}
    (hk : CornerSpectrumConverges p Z k) (hl : CornerSpectrumConverges p Z l) : k = l := by
  apply Subtype.ext
  funext j
  exact tendsto_nhds_unique (hk.actual_padded_tendsto p j) (hl.actual_padded_tendsto p j)

/-- For arbitrary matrices, regularity is exactly boundedness of the actual
monotone square-corner spectra. No probability measure is involved. -/
theorem regularMatrices_eq_boundedMonotoneCorners :
    regularMatrices p = boundedMonotoneCorners p := by
  ext Z
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨fun j => singularNumbers_corner_coordinate_monotone p Z j, ?_⟩
    obtain ⟨b, hb⟩ : ∃ b : ℤ, k.val 0 < (b : Exponent) := by
      cases h : k.val 0 using WithBot.recBotCoe with
      | bot => exact ⟨0, by simp⟩
      | coe z => exact ⟨z + 1, WithBot.coe_lt_coe.mpr (by omega)⟩
    have ht : Tendsto (cornerExponent p Z 0) atTop (𝓝 (k.val 0)) :=
      hk.actual_padded_tendsto p 0
    have hevent := ht.eventually_lt_const hb
    refine ⟨b, fun j N => ?_⟩
    obtain ⟨M, hM, hNM⟩ := (hevent.and (eventually_ge_atTop N)).exists
    exact ((antitone_cornerExponent p Z N (Nat.zero_le j)).trans
      (singularNumbers_corner_coordinate_monotone p Z 0 hNM)).trans hM.le
  · intro hZ
    exact ⟨boundedCornerSpectrum p Z, (boundedCornerSpectrum_spec p hZ).1⟩

theorem measurableSet_regularMatrices : MeasurableSet (regularMatrices p) := by
  rw [regularMatrices_eq_boundedMonotoneCorners p]
  exact measurableSet_boundedMonotoneCorners p

/-- The measurable extension is the literal source spectrum map at every
regular matrix, not merely almost everywhere under invariant laws. -/
theorem CornerSpectrumConverges.boundedCornerSpectrum_eq {Z : InfMat p} {k : Delta}
    (hk : CornerSpectrumConverges p Z k) : boundedCornerSpectrum p Z = k := by
  have hZ : Z ∈ boundedMonotoneCorners p := by
    rw [← regularMatrices_eq_boundedMonotoneCorners p]
    exact ⟨k, hk⟩
  exact ((boundedCornerSpectrum_spec p hZ).1).unique p hk

/-- The source map on the Borel regular locus. -/
def regularSpectrum (Z : regularMatrices p) : Delta := boundedCornerSpectrum p Z.val

theorem measurable_regularSpectrum : Measurable (regularSpectrum p) :=
  (measurable_boundedCornerSpectrum p).comp measurable_subtype_coe

theorem regularSpectrum_spec (Z : regularMatrices p) :
    CornerSpectrumConverges p Z.val (regularSpectrum p Z) := by
  obtain ⟨k, hk⟩ := Z.property
  change CornerSpectrumConverges p Z.val (boundedCornerSpectrum p Z.val)
  rw [hk.boundedCornerSpectrum_eq p]
  exact hk

end PadicHua
