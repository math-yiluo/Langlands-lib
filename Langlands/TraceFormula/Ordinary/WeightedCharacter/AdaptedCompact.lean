import Langlands.TraceFormula.Ordinary.WeightedCharacter.SquareLine
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionTargets
import Langlands.BruhatTits.Iwasawa.PointProducts

/-! # Simultaneous compact models for opposite intertwining operators -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Plancherel Langlands.HarishChandraSchwartz
open Langlands.BruhatTits.SpecialCompact Langlands.BruhatTits.Iwasawa

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace

/-- The same compact subgroup works for both directions of every opposite pair
coming from the given torus. -/
def AdaptedAtTorus {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (K : OpenSubgroup (rationalPoints G)) : Prop :=
  ∀ ξ : cocharacterLattice T, ∃ C : OppositeCompact (CommGroupScheme.groupHom ξ ≫ i), C.K = K

/-- Existence for arbitrary cocharacters, with a uniform choice and a
criterion for reusing a fixed compact subgroup at a maximal split torus. -/
def AdaptedCompactStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (_hG : IsConnectedReductive G),
    (∀ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G, Nonempty (OppositeCompact χ)) ∧
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
      (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice T) (_hν : IsGenericCocharacter i ν),
      (∃ K : OpenSubgroup (rationalPoints G), WeakExpansion.IsSpecialVertexCompact ν hi K ∧
        ParabolicPointProductFamily i ν K.toSubgroup ∧ AdaptedAtTorus i K) ∧
      ∀ K : OpenSubgroup (rationalPoints G), SpecialCompactProperties F i ν K.toSubgroup →
        DynamicParabolicProducts K.toSubgroup → AdaptedAtTorus i K

end Langlands.TraceFormula.Ordinary.WeightedCharacter
