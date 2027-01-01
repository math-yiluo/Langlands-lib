import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryCentral

/-! # Finite matrices for central Hecke tests in the compact picture -/

noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel UniformSpace

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviPresentations

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2

open MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.HarishChandraSchwartz
open FixedLevel
open scoped CompactlySupported

/-- A central Hecke test has a compact lift and a common finite level in
all the compact pictures at a fixed vertex. Compression of a lift gives
an analytic matrix on the full parameter space agreeing with the action
of every lift on the central-character subspace. -/
def GalleryHeckeStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (M : GalleryModels.{u,uV} χ) (x : GalleryVertex χ) (A : M.Action x)
    (Z : Subgroup (rationalPoints G)) [Z.Normal] (ζ : Hecke.SmoothUnitaryCharacter Z),
    Z ≤ Subgroup.center (rationalPoints G) → IsClosed (Z : Set (rationalPoints G)) →
    ∀ hZM : Z ≤ levi χ, M.CentralAtBase hZM ζ.toMonoidHom →
    ∀ (vol : Measure (rationalPoints G)) [IsHaarMeasure vol] [IsMulRightInvariant vol]
      (volZ : Measure Z) [IsHaarMeasure volZ] [volZ.Regular] [IsMulRightInvariant volZ]
      [MeasurableSpace (LeftQuotient Z)] (ν : Measure (LeftQuotient Z)),
    IsCompatible Z vol volZ ν → ∀ f : NonarchimedeanHecke Z ζ,
    (∃ φ : C_c(rationalPoints G, ℂ), CentralLift.project volZ ζ.toMonoidHom φ = (f : _ → ℂ)) ∧
    (∃ J : CompactOpenSubgroup (rationalPoints G), J.toSubgroup ≤ M.K.toSubgroup ∧
      IsBiInvariant J.toSubgroup (f : _ → ℂ)) ∧
    ∀ J : CompactOpenSubgroup (rationalPoints G), J.toSubgroup ≤ M.K.toSubgroup →
      IsBiInvariant J.toSubgroup (f : _ → ℂ) →
    let V := fixedVectors (A.ρ 0) J.toSubgroup
    (∀ t, fixedVectors (A.ρ t) J.toSubgroup = V) ∧
    (∀ y ∈ V, ∃ v : M.model x, (v : Completion (M.model x)) = y) ∧
    ∃ hV : FiniteDimensional ℂ V,
    letI := hV
    ∀ φ : C_c(rationalPoints G, ℂ), CentralLift.project volZ ζ.toMonoidHom φ = (f : _ → ℂ) →
    let P := project V
    let I := fun t => P.comp ((A.integrate vol φ t).comp P)
    AnalyticOnNhd ℝ I Set.univ ∧
    (∀ t, P.comp (I t) = I t ∧ (I t).comp P = I t) ∧
    ∀ t ∈ M.centralDirections hZM, ∀ ψ : C_c(rationalPoints G, ℂ),
      CentralLift.project volZ ζ.toMonoidHom ψ = (f : _ → ℂ) → A.integrate vol ψ t = I t


end Langlands.TraceFormula.Ordinary.WeightedCharacter
