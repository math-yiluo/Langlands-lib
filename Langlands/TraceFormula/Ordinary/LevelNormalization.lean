import Langlands.TraceFormula.Ordinary.LevelProjection
import Langlands.TraceFormula.Ordinary.CentralQuotientMeasures
import Langlands.Analysis.Local.QuotientMass

/-! # Normalizing the quotient measure of an outside level -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.QuotientIntegration
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.TraceFormula.Ordinary.CentralDatum.Level

open CentralFibre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

attribute [local instance] CentralDatum.invariant secondCountableDomain

variable [mq : MeasurableSpace (LeftQuotient (kernel A.Z))]
  [bq : BorelSpace (LeftQuotient (kernel A.Z))] {dg : Measure (normOneSubgroup F G)}
  {ν : Measure (LeftQuotient (kernel A.Z))}

section Push

variable [mr : MeasurableSpace (LeftQuotient L.centre)]

/-- Push the restriction of the norm-one quotient measure to the local quotient. -/
def levelPush (ν : Measure (LeftQuotient (kernel A.Z))) : Measure (LeftQuotient L.centre) :=
  (ν.restrict L.levelSet).map L.placeClass

variable [br : BorelSpace (LeftQuotient L.centre)]

theorem levelPush_apply {T : Set (LeftQuotient L.centre)} (ht : MeasurableSet T) :
    L.levelPush ν T = ν (L.placeClass ⁻¹' T ∩ L.levelSet) := by
  rw [levelPush, Measure.map_apply L.continuous_placeClass.measurable ht,
    Measure.restrict_apply (L.continuous_placeClass.measurable ht)]

theorem levelPush_ne_zero (hν : IsCompatible (kernel A.Z) dg A.dz ν) :
    L.levelPush ν ≠ 0 := by
  have := hν.isOpenPosMeasure
  apply Measure.measure_univ_ne_zero.mp
  rw [L.levelPush_apply MeasurableSet.univ, Set.preimage_univ, Set.univ_inter]
  exact L.isClopen_levelSet.isOpen.measure_ne_zero ν
    ⟨_, (L.levelSet_mk 1).mpr L.levelGroup.one_mem⟩

theorem levelPush_right (hν : IsCompatible (kernel A.Z) dg A.dz ν) (y : L.Domain) :
    MeasurePreserving (rightTranslate L.centre y) (L.levelPush ν) (L.levelPush ν) := by
  obtain ⟨p,rfl⟩ := L.corrected_surjective y
  have hm := L.continuous_placeClass.measurable
  have hr := (hν.right_invariant p.2.val).restrict_preimage L.isClopen_levelSet.isOpen.measurableSet
  rw [L.levelSet_translate p.2] at hr
  have hy := (rightTranslate L.centre (L.corrected p)).continuous.measurable
  refine ⟨hy, ?_⟩
  rw [levelPush, Measure.map_map hy hm]
  calc
    _ = (ν.restrict L.levelSet).map
        (L.placeClass ∘ rightTranslate (kernel A.Z) p.2.val) := by
      apply Measure.map_congr
      exact (ae_restrict_mem L.isClopen_levelSet.isOpen.measurableSet).mono
        fun q hq => (L.placeClass_translate p q hq).symm
    _ = _ := by rw [← Measure.map_map hm hr.measurable, hr.map_eq]

theorem levelPush_regular [LocallyOfFiniteType G.X.hom] [LocallyCompactSpace L.Domain]
    (hν : IsCompatible (kernel A.Z) dg A.dz ν) : (L.levelPush ν).Regular := by
  have := hν.regular
  let _ := leftQuotient_t2Space L.centre L.closed_centre
  let _ := leftQuotient_locallyCompactSpace L.centre
  have : SecondCountableTopology (LeftQuotient L.centre) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap L.centre)
  have : IsFiniteMeasureOnCompacts (L.levelPush ν) := by
    constructor
    intro T ht
    rw [L.levelPush_apply ht.measurableSet]
    exact (L.compact_level_preimage ht).measure_lt_top
  infer_instance

end Push

variable [LocallyOfFiniteType G.X.hom] {L} (d : L.Measures)

/-- Scale local ambient Haar and the central quotient together, keeping the
measure on the centre unchanged. -/
def Measures.scale (c : ℝ≥0) (hc : c ≠ 0) : L.Measures where
  lc := d.lc
  dg := c • d.dg
  haar := let _ := d.haar; Measure.IsHaarMeasure.nnreal_smul d.dg hc
  dz := d.dz
  haarZ := d.haarZ
  rightZ := d.rightZ
  quot := d.quot
  dq := c • d.dq
  compat := let _ := d.rightZ; let _ := d.quot; d.compat.smul_ambient hc

theorem levelPush_eq_smul (hd : @BorelSpace (LeftQuotient L.centre) _ d.quot)
    (hν : IsCompatible (kernel A.Z) dg A.dz ν) :
    let _ := d.quot
    ∃ c : ℝ≥0, c ≠ 0 ∧ L.levelPush ν = c • d.dq := by
  let _ := d.quot
  let _ := d.lc
  let _ := d.haarZ
  let _ := d.rightZ
  have : LocallyCompactSpace L.centre := L.closed_centre.locallyCompactSpace
  have : SecondCountableTopology L.centre :=
    TopologicalSpace.Subtype.secondCountableTopology (L.centre : Set L.Domain)
  have := d.compat.regular
  have := L.levelPush_regular hν
  obtain ⟨c,hc,he⟩ := exists_pos_smul_eq_of_rightInvariant_quotient L.centre
    L.closed_centre d.dz (L.levelPush ν) d.dq (L.levelPush_ne_zero hν) d.compat.nonzero
    (L.levelPush_right hν) d.compat.right_invariant
  exact ⟨c.toNNReal, (Real.toNNReal_pos.mpr hc).ne',he⟩

theorem exists_scale_atLevel (hd : @BorelSpace (LeftQuotient L.centre) _ d.quot)
    (hν : IsCompatible (kernel A.Z) dg A.dz ν) :
    ∃ (c : ℝ≥0) (hc : c ≠ 0), AtLevel (d.scale c hc) ν := by
  let _ := d.quot
  obtain ⟨c,hc,he⟩ := levelPush_eq_smul d hd hν
  exact ⟨c,hc,L.isClopen_levelSet.isOpen.measurableSet,L.continuous_placeClass.measurable,he⟩

theorem atLevel_iff_volume (hd : @BorelSpace (LeftQuotient L.centre) _ d.quot)
    (hν : IsCompatible (kernel A.Z) dg A.dz ν) (T : Set (LeftQuotient L.centre))
    (ht : @MeasurableSet _ d.quot T) (hp : d.dq T ≠ 0) (hf : d.dq T ≠ ∞) :
    AtLevel d ν ↔ ν (L.placeClass ⁻¹' T ∩ L.levelSet) = d.dq T := by
  let _ := d.quot
  rw [← L.levelPush_apply ht]
  constructor
  · intro h
    exact congrArg (fun m : Measure (LeftQuotient L.centre) => m T) h.2.map_eq
  intro he
  obtain ⟨c,_,hc⟩ := levelPush_eq_smul d hd hν
  change L.levelPush ν = (c : ℝ≥0∞) • d.dq at hc
  rw [hc, Measure.smul_apply, smul_eq_mul] at he
  have h1 : (c : ℝ≥0∞) = 1 := by
    calc
      _ = (c : ℝ≥0∞) * (d.dq T * (d.dq T)⁻¹) := by rw [ENNReal.mul_inv_cancel hp hf, mul_one]
      _ = 1 := by rw [← mul_assoc, he, ENNReal.mul_inv_cancel hp hf]
  rw [h1, one_smul] at hc
  exact ⟨L.isClopen_levelSet.isOpen.measurableSet,L.continuous_placeClass.measurable,hc⟩

end Langlands.TraceFormula.Ordinary.CentralDatum.Level
