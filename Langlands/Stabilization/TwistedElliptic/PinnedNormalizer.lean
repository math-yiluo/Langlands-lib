import Langlands.Stabilization.TwistedElliptic.PinnedChamber
import Langlands.GroupScheme.Rational.Characters

/-! # Realizing transporters of regular cocharacters in a reductive subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false

/-- If a connected reductive subgroup contains the pinned fixed tangent vectors
and a strictly dominant regular cocharacter, ambient conjugacy of its regular
cocharacters is realized inside the subgroup, modulo the source torus. -/
def PinnedNormalizerStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (e : p.Iso p) (j : H ⟶ G),
    IsConnectedReductive H → IsClosedSubgroup j →
    (∀ X : Additive (lieKernel G (CommRingCat.of k)),
      Lie.targetMapLinear e.groupIso.hom (CommRingCat.of k) X = X →
      X.toMul.val ∈ (SubgroupFunctor.range j).carrier _) →
    ∀ (nu : cocharacterLattice p.torus),
    (∀ a ∈ p.base.support, 0 < latticePairing p.torus (p.rootDatum.root a) nu) →
    IsRegularCocharacter p.inclusion nu →
    ∀ (z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H),
    z ≫ j = CommGroupScheme.groupHom nu ≫ p.inclusion →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of k))} (t : T.toGrp ⟶ G),
    IsMaximalTorus t →
    ∀ (v w : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H),
    Dynamic.centralizer (v ≫ j) = SubgroupFunctor.range t →
    ∀ x : rationalPoints G, (v ≫ j) ≫ (G.innerIso x).hom = w ≫ j →
    ∃ y : rationalPoints H, (y ≫ j.hom.hom)⁻¹ * x ∈
      (SubgroupFunctor.range t).carrier (Over.mk (𝟙 _))

end Langlands.Stabilization.TwistedElliptic
