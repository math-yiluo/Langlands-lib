import Langlands.TraceFormula.CompactRationalTraceGeometry
import Langlands.TraceFormula.ExtendTwistedGeometricMeasures

/-! # Compatible orbital measures with unit rational centralizer covolume -/

noncomputable section

open MeasureTheory Topology
open scoped ENNReal NNReal
open Langlands.Global Langlands.QuotientIntegration Langlands.BaseChange

namespace Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [PolishSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- A rational centralizer with compact rational quotient admits compatible measures
with rational covolume one. -/
theorem exists_unitCovolume_geometricMeasures (μH : Measure H) [μH.IsHaarMeasure]
    [μH.IsMulRightInvariant] (Γ : Subgroup H) [DiscreteTopology Γ] (r : H)
    (hcpt : CompactSpace
      (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id H) r)))) :
    ∃ d : TwistedGeometricMeasures Γ (MonoidHom.id H) r μH, d.rational Set.univ = 1 := by
  let C := twistedCentralizer (MonoidHom.id H) r
  let D := Γ.subgroupOf C
  have hC : IsClosed (C : Set H) := isClosed_twistedCentralizer _ continuous_id _
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : PolishSpace C := hC.polishSpace
  let : DiscreteTopology D := discreteTopology_subgroupOf Γ C
  have hD : IsClosed (D : Set C) := Subgroup.isClosed_of_discreteTopology
  let μC : Measure C := Measure.haar
  let : μC.IsMulRightInvariant := compactDiscreteQuotientHaarRightInvariant C D
    (SetLike.isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology D›) hcpt
  let : (Measure.count : Measure D).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  obtain ⟨νR, hνR⟩ := compatibleMeasureExists D hD μC Measure.count
  let : (νR : Measure (LeftQuotient D)).Regular := hνR.regular
  have htop : νR Set.univ ≠ ⊤ := (isCompact_univ.measure_lt_top (μ := νR)).ne
  have hne : νR Set.univ ≠ 0 := fun h => hνR.nonzero (Measure.measure_univ_eq_zero.mp h)
  let a : ℝ≥0 := (νR Set.univ).toNNReal⁻¹
  have hcoe : ((νR Set.univ).toNNReal : ℝ≥0∞) = νR Set.univ := ENNReal.coe_toNNReal htop
  have hbase : (νR Set.univ).toNNReal ≠ 0 := fun h => hne (by rw [← hcoe, h]; rfl)
  have ha : a ≠ 0 := inv_ne_zero hbase
  let μ : Measure C := a • μC
  let : μ.IsHaarMeasure := Measure.IsHaarMeasure.smul _ (ENNReal.coe_ne_zero.mpr ha)
    ENNReal.coe_ne_top
  let : μ.IsMulRightInvariant := inferInstanceAs ((a • μC).IsMulRightInvariant)
  obtain ⟨ν, hν⟩ := compatibleMeasureExists C hC μH μ
  obtain ⟨νR', hνR'⟩ := compatibleMeasureExists D hD μ Measure.count
  have hscale : νR' = a • νR := by
    simpa only [one_smul] using hνR.smul_eq_smul hD hνR' (a := a) (b := 1) rfl
      (one_smul _ _).symm
  refine ⟨⟨μ, inferInstance, inferInstance, inferInstance, ν, νR', hν, hνR'⟩, ?_⟩
  change νR' Set.univ = 1
  rw [hscale, Measure.smul_apply]
  change (a : ℝ≥0∞) * νR Set.univ = 1
  rw [show (a : ℝ≥0∞) = (νR Set.univ)⁻¹ by
    rw [← hcoe, ENNReal.coe_inv hbase]]
  exact ENNReal.inv_mul_cancel hne htop

end Langlands.TraceFormula
