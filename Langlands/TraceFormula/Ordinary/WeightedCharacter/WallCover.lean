import Langlands.TraceFormula.Ordinary.WeightedCharacter.WallCompact
import Langlands.TraceFormula.Ordinary.WeightedCharacter.AdaptedCompact

/-! # A common compact subgroup for the gallery and its wall Levis -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open DynamicCommonLeviComposition DynamicCommonLeviPresentations

universe u

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace

/-- The ambient group admits compatible opposite compact pictures for all
cocharacters centralizing the parameter Levi, and inner Iwasawa decompositions
at all walls of that Levi, with the same ambient compact subgroup. -/
def GalleryCompact {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (K : OpenSubgroup (rationalPoints G)) : Prop :=
  (∀ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G,
    Dynamic.centralizer χ ≤ Dynamic.centralizer ψ → ∃ C : OppositeCompact ψ, C.K = K) ∧
  ∀ {x y : GalleryVertex χ} (W : DynamicRankOneWall χ x.val y.val), Wall.Cover K W

/-- A single maximal split torus suffices for all gallery walls of any
parameter Levi containing that torus. Such a compact exists for every χ. -/
def WallCoverStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (_hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G),
    (∃ K : OpenSubgroup (rationalPoints G), IsCompact (K : Set (rationalPoints G)) ∧
      GalleryCompact χ K) ∧
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G},
      IsMaximalSplitTorus i → SubgroupFunctor.range i ≤ Dynamic.centralizer χ →
        ∀ K : OpenSubgroup (rationalPoints G), AdaptedAtTorus i K → GalleryCompact χ K

end Langlands.TraceFormula.Ordinary.WeightedCharacter
