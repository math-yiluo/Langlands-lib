import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSemistandardSchwartz
import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryCentral

/-! # Central Schwartz estimates in the compact gallery -/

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

/-- The same spherical function and central quotient height work for every
vertex and every real parameter preserving the central twist along its line. -/
def GallerySchwartzStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (M : GalleryModels.{u,uV} χ) (x : GalleryVertex χ) (A : M.Action x)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    (hi : IsMaximalSplitTorus i), SubgroupFunctor.range i ≤ Dynamic.centralizer χ →
    ∀ (ν : cocharacterLattice S), IsGenericCocharacter i ν →
    ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
      (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup),
    WeakExpansion.IsSpecialVertexCompact ν hi K →
    ∀ (Z : Subgroup (rationalPoints G)) (ζ : Z →* Circle),
    Z ≤ Subgroup.center (rationalPoints G) → IsClosed (Z : Set (rationalPoints G)) →
    ∀ hZM : Z ≤ levi χ, M.CentralAtBase hZM ζ →
    ∀ (N : ℕ) [Nonempty (Fin N)] (r : MatrixRepresentation G (Fin N)), IsClosedSubgroup r →
    ∀ (vol : Measure (rationalPoints G)) [IsHaarMeasure vol]
      (volZ : Measure Z) [IsHaarMeasure volZ] [IsMulRightInvariant volZ]
      [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
      (volQ : Measure (LeftQuotient Z)), IsCompatible Z vol volZ volQ →
    ∀ t ∈ M.centralDirections hZM, RGroup.SchwartzData (A.ρ t) Z ζ (rationalXi hK hPK)
      (centralInfHeight Z (rationalHeight (F := F) r)) vol volZ volQ

end Langlands.TraceFormula.Ordinary.WeightedCharacter
