import Langlands.TraceFormula.Ordinary.WeightedCharacter.MaximalAxis
import Langlands.Representation.Plancherel.DynamicRankOneGalleryFactors

/-! # Transverse twists and the actual rank-one gallery intertwiner -/

noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open DynamicCommonLeviComposition
open Aubert.General.RepresentedParabolic DynamicCommonLeviPresentations
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviStructuralComparison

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
  equalitySubgroupMeasurable equalitySubgroupBorel

namespace Wall

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ parameterScheme χ}
  (hG : IsConnectedReductive G) (ha : IsSplitComponent a)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))

local notation "d" => galleryVertexData hG ha

variable {x y : GalleryVertex χ} (W : DynamicRankOneWall χ x.val y.val)

local notation "I" => representedInduction hG
local notation "J" => galleryIntegralOperator hG ha K hK
local notation "PQ" => representedIsPQRegular hG (d x) (d y)
local notation "Scalar" => IsGalleryCompositeScalar hG ha K hK

/-- The same character relation on any one right translate of the wall Levi
before and after applying the represented integral intertwiner. -/
def Covariant (eta : rationalPoints W.wall.M →* ℂˣ)
    (nu : Induction.SmoothCharacter ℂ (rationalPoints (parameterScheme χ))) : Prop :=
  ∀ σ : SmoothRep.{0, u, uV} ℂ (rationalPoints (parameterScheme χ)),
    let σ' := σ.twist nu.toMonoidHom nu.isOpen_ker
    PQ σ → PQ σ' →
      (∀ (g : rationalPoints G) (s : I (d x) σ) (s' : I (d x) σ'),
        (∀ m : rationalPoints W.wall.M,
          let t := rationalPoints.map (W.wall.m ≫ W.wall.p) m * g
          Induction.eval _ _ s' t = (eta m : ℂ) • Induction.eval _ _ s t) →
        ∀ m : rationalPoints W.wall.M,
          let t := rationalPoints.map (W.wall.m ≫ W.wall.p) m * g
          Induction.eval _ _ (J σ' x y s') t = (eta m : ℂ) • Induction.eval _ _ (J σ x y s) t) ∧
      (representedIsPQRegular hG (d y) (d x) σ → representedIsPQRegular hG (d y) (d x) σ' →
        ∀ c, Scalar σ x y c → Scalar σ' x y c)

end Wall

/-- Every wall admits a transverse coordinate. Equality in this coordinate
relates the two twists by a unitary character of the wall Levi, and each
such character acts covariantly on the actual gallery operator. -/
def WallTwistStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ parameterScheme χ}
    (hG : IsConnectedReductive G) (ha : IsSplitComponent a)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    {x y : GalleryVertex χ} (W : DynamicRankOneWall χ x.val y.val),
    letI : IsAffineHom W.wall.M.X.hom := W.wall.levi.isConnectedReductive.isAffineHom
    letI : IsAffine W.wall.M.X.left := isAffine_of_isAffineHom W.wall.M.X.hom
    letI : Smooth W.wall.M.X.hom := W.wall.levi.isConnectedReductive.smooth
    letI : TopologicalSpace (rationalPoints W.wall.M) := leviPointTopology W.wall.m W.wall.levi
    let f := W.wall.l ≫ W.wall.q
    let res := rationalUnitaryUnramifiedCharacterRestrict f
    ∃ k v, TransverseAxis f k v ∧
      (∀ z (w w' : rationalImageImaginaryParameters (parameterScheme χ)),
        (w.val k).im = (w'.val k).im → ∃ eta, unitaryTwist (parameterScheme χ) z w' 1 =
          res eta * unitaryTwist (parameterScheme χ) z w 1) ∧
      ∀ eta, Wall.Covariant.{u,uV} hG ha K hK W eta.val.toMonoidHom
        ⟨(res eta).val.toMonoidHom, unramifiedCharacter_isOpen_ker (normCharacters χ)
          (unitaryToUnramified (parameterScheme χ) (res eta))⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter
