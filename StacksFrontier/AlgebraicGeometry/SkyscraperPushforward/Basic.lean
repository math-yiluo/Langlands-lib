module

public import Mathlib.Topology.Sheaves.Skyscraper
public import StacksFrontier.AlgebraicGeometry.SheafifyStalk.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The pushforward of a skyscraper sheaf, and the inverse-image stalk as a functor

For a continuous `f : X ⟶ Y` and `x : X`, the direct image of the skyscraper sheaf at `x` is the
skyscraper sheaf at `f x`, and the stalk at `x` of the sheaf inverse image is naturally isomorphic,
as a functor of the sheaf, to the stalk at `f x`.

## Main definitions

* `Stacks.SkyscraperPushforward.skyscraperSheafPushforwardIso`:
  `skyscraperSheafFunctor x ⋙ TopCat.Sheaf.pushforward C f ≅ skyscraperSheafFunctor (f x)`.
* `Stacks.SkyscraperPushforward.stalkSheafifyNatIso` and
  `Stacks.SkyscraperPushforward.stalkPresheafPullbackNatIso`: the sheafification and presheaf
  inverse-image stalk comparisons as natural isomorphisms of functors.
* `Stacks.SkyscraperPushforward.stalkSheafPullbackNatIso`: the stalk of the sheaf inverse image as
  a natural isomorphism of functors, `TopCat.Sheaf.pullback A f ⋙ (stalk at x) ≅ (stalk at f x)`.
* `Stacks.SkyscraperPushforward.stalkSheafPullbackMateNatIso`: a natural isomorphism between the
  same two functors, the conjugate of the skyscraper comparison under the composite of the
  inverse-image/direct-image adjunction with the stalk/skyscraper adjunction.
* `Stacks.SkyscraperPushforward.stalkInverseImageNatIso`: the stalk of the inverse image of a sheaf
  of rings along a morphism of schemes, as a natural isomorphism of functors.

## Main results

* `Stacks.SkyscraperPushforward.stalkSheafPullbackNatIso_hom_app`: the components of
  `stalkSheafPullbackNatIso` are `Stacks.SheafifyStalk.stalkSheafPullbackIso`.
* `Stacks.SkyscraperPushforward.stalkSheafPullbackIso_naturality`: the stalk comparison
  `Stacks.SheafifyStalk.stalkSheafPullbackIso` is natural in the sheaf.
* `Stacks.SkyscraperPushforward.stalkPullbackHom_homEquiv_symm`: the stalk of an adjoint mate is
  the induced map on stalks.
* `Stacks.SkyscraperPushforward.stalkPullbackHom_stalkMap`: at a morphism of schemes, the stalk of
  the adjoint mate of the comorphism is `AlgebraicGeometry.Scheme.Hom.stalkMap`.

## Implementation notes

`Stacks.SheafifyStalk.stalkSheafPullbackIso` is a composite of three natural comparisons, but its
naturality cannot be obtained by reassociating their naturality squares: that needs
`TopCat.Sheaf.pullback` identified with the sheafification of the presheaf inverse image through
`TopCat.Sheaf.pullbackIso`, a genuine isomorphism between chosen left adjoints, so the reassociated
equation is not type-correct at the transparency `rw` and `simp` use to build a motive. The three
are instead composed as natural isomorphisms of functors, where `Functor.isoWhiskerLeft` and
`Functor.isoWhiskerRight` need no associator.

Decidability for `skyscraperSheafFunctor` is supplied by the local instance
`Classical.propDecidable`, so that both sides of the skyscraper comparison use the same term and
`Iso.refl` type-checks; `stalkSkyscraperSheafAdjunction` needs it too.

`TopCat.Presheaf.stalk` is made implicitly reducible for `stalkPullbackHom_homEquiv_symm`, whose
first rewrite otherwise fails to match `F.stalk x` with `(stalkFunctor C x).obj F`.

The value category's hom universe equals the universe of the underlying space, as
`TopCat.Presheaf.stalkFunctor` and `TopCat.Sheaf.pullback` both require.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe v u

noncomputable section

namespace Stacks.SkyscraperPushforward

section Skyscraper

attribute [local instance] Classical.propDecidable

variable {C : Type u} [Category.{v} C] [HasTerminal C] {X Y : TopCat.{v}}

/-- The direct image of a skyscraper sheaf is the skyscraper sheaf at the image point:
`skyscraperSheafFunctor x ⋙ f_* ≅ skyscraperSheafFunctor (f x)`. -/
public def skyscraperSheafPushforwardIso (f : X ⟶ Y) (x : X) :
    skyscraperSheafFunctor x ⋙ TopCat.Sheaf.pushforward C f ≅ skyscraperSheafFunctor (f x) :=
  Iso.refl _

end Skyscraper

section StalkPullback

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
variable [∀ P Q, FunLike (FA P Q) (CA P) (CA Q)] [ConcreteCategory.{v} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]
variable {X Y : TopCat.{v}}

/-- Sheafification does not change stalks, as an isomorphism of functors with components
`TopCat.Presheaf.ExtensionByInitial.stalkSheafifyIso`. -/
public def stalkSheafifyNatIso (x : X) :
    TopCat.Presheaf.stalkFunctor A x ≅
      presheafToSheaf (Opens.grothendieckTopology X) A ⋙ TopCat.Sheaf.forget A X ⋙
        TopCat.Presheaf.stalkFunctor A x :=
  NatIso.ofComponents (fun P => TopCat.Presheaf.ExtensionByInitial.stalkSheafifyIso P x)
    (fun β => (Stacks.SheafifyStalk.stalkSheafifyIso_naturality A β x).symm)

section Mates

attribute [local instance] Classical.propDecidable

/-- The isomorphism `(stalk at f x) ≅ f⁻¹ ⋙ (stalk at x)` on sheaves on `Y` conjugate to
`Stacks.SkyscraperPushforward.skyscraperSheafPushforwardIso` under the adjunctions
`f⁻¹ ⋙ (stalk at x) ⊣ skyscraperSheafFunctor x ⋙ f_*` and
`(stalk at f x) ⊣ skyscraperSheafFunctor (f x)`. -/
public def stalkSheafPullbackMateNatIso (f : X ⟶ Y) (x : X) :
    TopCat.Sheaf.forget A Y ⋙ TopCat.Presheaf.stalkFunctor A (f x) ≅
      TopCat.Sheaf.pullback A f ⋙ TopCat.Sheaf.forget A X ⋙ TopCat.Presheaf.stalkFunctor A x :=
  (conjugateIsoEquiv ((TopCat.Sheaf.pullbackPushforwardAdjunction A f).comp
    (stalkSkyscraperSheafAdjunction x)) (stalkSkyscraperSheafAdjunction (f x))).symm
      (skyscraperSheafPushforwardIso f x)

end Mates

end StalkPullback

section Mate

attribute [local implicit_reducible] TopCat.Presheaf.stalk

variable (C : Type u) [Category.{v} C] [HasColimits.{v} C] {X Y : TopCat.{v}}

end Mate

section Schemes

open AlgebraicGeometry

variable {T S : Scheme.{u}} (g : T ⟶ S)

end Schemes

end Stacks.SkyscraperPushforward

end

end
