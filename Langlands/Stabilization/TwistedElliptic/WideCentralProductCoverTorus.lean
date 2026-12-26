import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm

/-! # Cover times torus on geometric adelic points of a central product inside an ambient group

The form of the decomposition of `WideCoverTorusStatement` in which the cover and the torus are
given by their maps into an ambient group, as for the connected enlargements of Labesse,
*Stable twisted trace formula: elliptic terms* (2004), IV.2, p. 513.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- Let `a : A ⟶ K` be a closed connected reductive subgroup of a group scheme `K` over a number
field `F`. Let `m : M ⟶ K` be a closed subgroup contained in `A`, let `e : E ⟶ M` be a
homomorphism that is an open immersion, and let `π : C ⟶ D`, `d : D ⟶ E` be a simply connected
cover of the derived subgroup of `E`. Assume that every point of `A` is, after an fppf cover of
the test scheme, the product of a central point of `K` and a point of `m(M)`. Let `t : T ⟶ K` be
a closed torus contained in `A` that is maximal among the closed tori of `K` contained in `A`.
Then every point of `A` over `F̄ ⊗_F 𝔸_F` is a product `(π ≫ d ≫ e ≫ m)(X) · t(s)`. -/
def WideCentralProductCoverTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {K A M E D C : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (a : A ⟶ K) (m : M ⟶ K) (e : E ⟶ M) (d : D ⟶ E) (π : C ⟶ D) (t : T.toGrp ⟶ K),
    IsConnectedReductive A → IsClosedSubgroup a →
    IsClosedSubgroup m → SubgroupFunctor.range m ≤ SubgroupFunctor.range a →
    IsOpenImmersion e.hom.hom.left → IsSimplyConnectedDerivedCover d π →
    (∀ (U : Over (Spec (CommRingCat.of F))) (y : U ⟶ K.X),
      y ∈ (SubgroupFunctor.range a).carrier U →
      ∃ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ U),
        Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
        ∃ (w : V ⟶ K.X) (g : V ⟶ M.X),
          w ∈ (center K).carrier V ∧ p ≫ y = w * (g ≫ m.hom.hom)) →
    IsTorus T.toGrp → IsClosedSubgroup t →
    SubgroupFunctor.range t ≤ SubgroupFunctor.range a →
    (∀ (T' : CommGroupScheme (Spec (CommRingCat.of F))) (t' : T'.toGrp ⟶ K)
        (f : T.toGrp ⟶ T'.toGrp),
      IsTorus T'.toGrp → IsClosedSubgroup t' →
      SubgroupFunctor.range t' ≤ SubgroupFunctor.range a → f ≫ t' = t → IsIso f) →
    ∀ y : WidePoints K, y ∈ (wideMap a).range →
      ∃ (X : WidePoints C) (s : WidePoints T.toGrp),
        y = wideMap (π ≫ d ≫ e ≫ m) X * wideMap t s

end Langlands.Stabilization.TwistedElliptic
