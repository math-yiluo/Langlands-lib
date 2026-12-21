import Langlands.TraceFormula.Ordinary.CompactCentralLift
import Langlands.TraceFormula.Ordinary.ProjectedTests
import Langlands.TraceFormula.Ordinary.WeightedTrace
import Langlands.Global.LocalModularCharacterAdjointDeterminantStatement

/-! # Unitary classes and the ordinary trace on a central level -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.TraceFormula.Ordinary.CentralDatum.Level

open CentralFibre

universe u

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

abbrev Domain := ↥(localDomain L.V A.Z)

abbrev centre : Subgroup L.Domain := (localCenter L.V A.Z).subgroupOf (localDomain L.V A.Z)

theorem closed_centre : IsClosed (L.centre : Set L.Domain) :=
  A.closed.preimage ((ofPlaces F G L.V).continuous.comp continuous_subtype_val)

theorem centre_le : L.centre ≤ Subgroup.center L.Domain := by
  intro z hz
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Subtype.ext
  have he := Subgroup.mem_center_iff.mp (A.central (show ofPlaces F G L.V z.val ∈ A.Z from hz))
    (ofPlaces F G L.V x.val)
  simpa only [map_mul, atPlaces_ofPlaces, Subgroup.coe_mul] using congrArg (atPlaces F G L.V) he

theorem continuous_character : Continuous L.character := by
  refine A.continuous.comp (continuous_induced_rng.mpr ?_)
  change Continuous (fun z : L.centre => ofPlaces F G L.V z.val.val)
  exact (ofPlaces F G L.V).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- Unitary classes on the height subgroup with the prescribed central character. -/
abbrev Unitary := {π : UnitaryClass.{_,u} L.Domain // π.HasCharacter L.character}

variable [LocallyOfFiniteType G.X.hom]

local instance secondCountableDomain : SecondCountableTopology L.Domain := by
  let : SecondCountableTopology (PlacesPoints F G L.V) := inferInstance
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- The local measures in the central quotient integral. -/
structure Measures where
  [lc : LocallyCompactSpace L.Domain]
  dg : Measure L.Domain
  [haar : dg.IsHaarMeasure]
  dz : Measure L.centre
  [haarZ : dz.IsHaarMeasure]
  [rightZ : Measure.IsMulRightInvariant dz]
  [quot : MeasurableSpace (LeftQuotient L.centre)]
  dq : Measure (LeftQuotient L.centre)
  compat : IsCompatible L.centre dg dz dq

attribute [local instance] Measures.haar Measures.haarZ Measures.rightZ

variable {L} (d : L.Measures) (π : L.Unitary)

/-- Integrated central action on the subspace admitting a norm-one Hecke lift. -/
def action : L.space →ₗ[ℂ] (π.val.model.P.space →L[ℂ] π.val.model.P.space) :=
  letI := d.lc
  (π.val.centralAction d.dg d.dz L.character L.closed_centre L.continuous_character).comp
    (Submodule.inclusion (show L.space ≤ continuousTestSubmodule L.centre L.character from
      inf_le_left))

theorem action_eq (f : L.space) {g : C_c(L.Domain, ℂ)}
    (hg : CentralLift.project d.dz L.character g = f.val) :
    action d π f = π.val.model.integrated d.dg g :=
  letI := d.lc
  letI := d.quot
  π.val.centralAction_eq d.dg d.dz L.character L.closed_centre L.continuous_character
    L.centre_le π.property d.compat ⟨f.val, f.property.1⟩ hg

/-- Traceability is required only on the level space. -/
def Traceable : Prop := ∀ f : L.space, IsTraceClass (action d π f)

theorem traceable_iff : Traceable d π ↔ ∀ f : L.space, ∃ g : C_c(L.Domain, ℂ),
    CentralLift.project d.dz L.character g = f.val ∧ π.val.Traceable d.dg g := by
  constructor
  · intro ht f
    let _ := d.lc
    let f' : continuousTestSubmodule L.centre L.character := ⟨f.val, f.property.1⟩
    exact ⟨CentralLift.compactLift d.dz L.character L.closed_centre L.continuous_character f',
      CentralLift.project_compactLift d.dz L.character L.closed_centre L.continuous_character f',
      ht f⟩
  · intro ht f
    obtain ⟨g, hg, hg'⟩ := ht f
    rw [action_eq d π f hg]
    exact hg'

/-- The ordinary character is the trace of the integrated action. -/
def ordinaryTrace (ht : Traceable d π) : L.space →ₗ[ℂ] ℂ :=
  WeightedOperators.trace {
    space := π.val.model.P.space
    action := action d π
    traceClass := ht
    weight := ContinuousLinearMap.id ℂ _ }

theorem ordinaryTrace_apply (ht : Traceable d π) (f : L.space) :
    ordinaryTrace d π ht f = operatorTrace (action d π f) := by
  unfold ordinaryTrace
  rw [WeightedOperators.trace_unweighted _ rfl]

theorem ordinaryTrace_eq (ht : Traceable d π) (f : L.space) {g : C_c(L.Domain, ℂ)}
    (hg : CentralLift.project d.dz L.character g = f.val) :
    π.val.Traceable d.dg g ∧ ordinaryTrace d π ht f = π.val.character d.dg g := by
  have h := ht f
  rw [action_eq d π f hg] at h
  rw [ordinaryTrace_apply, action_eq d π f hg]
  exact ⟨h, rfl⟩

end Langlands.TraceFormula.Ordinary.CentralDatum.Level
