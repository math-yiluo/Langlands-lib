import Langlands.Representation.Plancherel.RationalUnitaryPoleShift
import Langlands.Representation.Plancherel.RationalRestrictionSurjectivity

/-! # Ambient twists fixing a product of unitary pole factors -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open scoped NNReal CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

local instance fixedPoleTopology {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology F G.X

/-- Avoiding zeros on a single orbit of unitary twists forces every active
basis direction to lie in the valuation kernel of the ambient morphism.
In particular, all complex ambient twists fix the product. -/
def FixedPoleProductStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (H G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (f : H ⟶ G)
    (qs : List (RationalUnitaryBasisPole H))
    (y : unitaryUnramifiedCharacters (fun ψ => (rationalNormCharacters H ψ).toMul)),
    let q := rationalUnitaryPoleProduct H qs
    (∀ x, q.val (unitaryToUnramified H (rationalUnitaryUnramifiedCharacterRestrict f x * y)) ≠ 0) →
    (∀ r ∈ qs, r.multiplicity ≠ 0 → rationalValuationImageMap f (r.basis 0).toMul = 1) ∧
    ∀ x z, q.val (rationalUnramifiedCharacterRestrict f x * z) = q.val z

end Langlands.TraceFormula.Ordinary.WeightedCharacter
