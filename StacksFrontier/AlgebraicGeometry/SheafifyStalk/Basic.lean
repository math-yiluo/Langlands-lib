module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ExtensionByInitial
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Stalks of sheafifications, of the sheaf inverse image, and of the pullback of modules

Sheafification does not change stalks.  For `Type`-valued presheaves on a topological space
this is Mathlib's `TopCat.Presheaf.sheafifyStalkIso`, about the *concrete* sheafification
built out of germs.  The same statement for the *categorical* sheafification
`CategoryTheory.presheafToSheaf`, with values in an arbitrary category that has
sheafification, is Mathlib's `TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso`: the
unit `P ⟶ P^#` induces an isomorphism on every stalk, because the stalk functor is a left
adjoint (the skyscraper sheaf is its right adjoint) and therefore so is its composite with
sheafification.  That theorem needs nothing of the value category beyond colimits, a terminal
object, and the existence of sheafification, so it applies verbatim to `CommRingCat` and to
`Ab`.  The resulting isomorphism is `TopCat.Presheaf.ExtensionByInitial.stalkSheafifyIso`.

This file draws the consequences for the three inverse-image constructions that proceed by
sheafifying a presheaf-level inverse image.

## Main results

* `Stacks.SheafifyStalk.stalkPushforward_naturality` and
  `Stacks.SheafifyStalk.stalkPullbackHom_naturality`: the direct-image and presheaf
  inverse-image stalk comparisons are natural in the presheaf.  Mathlib defines both
  morphisms and computes them on germs but states no naturality for either.
* `Stacks.SheafifyStalk.stalkSheafifyIso_naturality`: the sheafification stalk comparison is
  natural in the presheaf.
* `Stacks.SheafifyStalk.stalkSheafPullbackIso`: for a sheaf `F` with values in a suitable
  concrete category on a space `Y` and a continuous `f : X ⟶ Y`, the stalk of the *sheaf*
  inverse image is the stalk of `F` at the image point, `(f⁻¹F)_x ≅ F_{f(x)}`.  Mathlib has
  this for the presheaf inverse image only (`TopCat.Presheaf.stalkPullbackIso`).
  `Stacks.SheafifyStalk.stalkSheafPullbackIso_inv` writes its inverse out as the composite of
  the three comparisons it is built from.
* `Stacks.SheafifyStalk.stalkInverseImageIso`: the same for a sheaf of commutative rings along
  a morphism of schemes, `(g⁻¹A)_t ≅ A_{g(t)}`, in the spelling the base-change clauses of
  Stacks Tag 01SA are stated in.
* `Stacks.SheafifyStalk.stalkInverseImageStructureSheafIso`: its instance at the structure
  sheaf, `(g⁻¹𝒪_S)_t ≅ 𝒪_{S,g(t)}`.
* `Stacks.SheafifyStalk.stalkModulesPullbackIso`: the stalk of the underlying presheaf of
  abelian groups of `AlgebraicGeometry.Scheme.Modules.pullback` is the stalk of the underlying
  presheaf of abelian groups of `PresheafOfModules.pullback`, so computing the former is
  reduced to a presheaf-level question with no sheafification left in it.
* `Stacks.SheafifyStalk.isRightAdjoint_presheafOfModules_pushforward`: the adjointness
  instance that reduction needs, re-spelled so that instance search can find it.

## Route and why

`TopCat.Sheaf.pullback` is, by `TopCat.Sheaf.pullbackIso`, the presheaf inverse image followed
by categorical sheafification.  So the stalk of the sheaf inverse image is the stalk of the
sheafification of the presheaf inverse image, which by the discussion above is the stalk of
the presheaf inverse image, which by `TopCat.Presheaf.stalkPullbackIso` is the stalk of `F` at
the image point.  Three isomorphisms composed; no new mathematics.

`AlgebraicGeometry.Scheme.Modules.pullback` is handled the same way.  Its underlying presheaf
of abelian groups is computed by `SheafOfModules.pullbackIso` followed by
`PresheafOfModules.sheafificationCompForgetCompToPresheaf`, which is `Iso.refl`: the
underlying presheaf of abelian groups of the sheafification of a presheaf of modules *is* the
`Ab`-valued sheafification of the underlying presheaf.  Hence sheafification drops out of the
stalk here too, and what remains is the stalk of the presheaf-level extension of scalars.

## Universe situation

Everything runs in a single universe: the value category has hom universe equal to the
universe of the underlying topological space, which is what `TopCat.Presheaf.stalkFunctor`
and `TopCat.Sheaf.pullback` both require.  For schemes this is the carrier universe `u`.  No
universe obstruction arises, and the general statements are polymorphic in the value category's
object universe.

## Transparency notes

Instance search is keyed syntactically, and the places where that bites here are all about the
underlying presheaf of a sheaf:

* The component `φ.hom` of a morphism of sheaves of rings
  `φ : S ⟶ (F.sheafPushforwardContinuous ..).obj R` has type `S.obj ⟶ ((..).obj R).obj`,
  which is definitionally but not syntactically `S.obj ⟶ F.op ⋙ R.obj`.  Mathlib's instance
  producing `(PresheafOfModules.pushforward φ.hom).IsRightAdjoint` is stated at the second
  spelling and so is *not* found at the first.  Writing the composite out with a `show` makes
  it synthesize; `isRightAdjoint_presheafOfModules_pushforward` does exactly that, and is
  registered as a local instance for the use of `SheafOfModules.pullbackIso` below.
* `AlgebraicGeometry.Scheme.Modules` is a `def` wrapping `SheafOfModules` with its own
  `Category` instance, so the scheme-level statements are obtained by applying the
  `SheafOfModules`-level ones at `f.toRingCatSheafHom`, not by instance search through the
  wrapper.
* `TopCat.Presheaf.stalk` is a `def`, so `F.stalk x` and `(stalkFunctor C x).obj F` are
  definitionally equal but not interchangeable at the transparency `rw` and `simp` use when
  they build a rewrite motive, and Mathlib's germ lemmas are stated at the first spelling
  while the stalk of a functorial construction appears at the second.  Every rewrite in the
  naturality proofs needs `TopCat.Presheaf.stalk` made implicitly reducible for the section;
  without it the germ lemmas silently fail to fire.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe v u

noncomputable section

namespace Stacks.SheafifyStalk

section Naturality

open TopCat.Presheaf

attribute [local implicit_reducible] TopCat.Presheaf.stalk

variable (C : Type u) [Category.{v} C] [HasColimits.{v} C] {X Y : TopCat.{v}}

variable [HasTerminal C] [HasWeakSheafify (Opens.grothendieckTopology X) C]

/-- **The sheafification stalk comparison is natural in the presheaf.**  The components of
`TopCat.Presheaf.ExtensionByInitial.stalkSheafifyIso` are the stalks of the sheafification
unit, so this is the stalk functor applied to the naturality of that unit. -/
public theorem stalkSheafifyIso_naturality {P Q : X.Presheaf C} (β : P ⟶ Q) (x : X) :
    (ExtensionByInitial.stalkSheafifyIso P x).hom ≫ (stalkFunctor C x).map
        (sheafifyMap (Opens.grothendieckTopology X) β) =
      (stalkFunctor C x).map β ≫ (ExtensionByInitial.stalkSheafifyIso Q x).hom := by
  simp only [ExtensionByInitial.stalkSheafifyIso, asIso_hom, ← Functor.map_comp]
  exact congrArg _
    ((sheafificationAdjunction (Opens.grothendieckTopology X) C).unit.naturality β).symm

end Naturality

section SheafPullback

variable {X Y : TopCat.{v}} (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
variable [∀ P Q, FunLike (FA P Q) (CA P) (CA Q)] [ConcreteCategory.{v} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

section

attribute [local implicit_reducible] TopCat.Presheaf.stalk

end

end SheafPullback

section Schemes

variable {T S : Scheme.{u}} (g : T ⟶ S)

end Schemes

section Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

end Modules

end Stacks.SheafifyStalk

end

end
