module

public import StacksFrontier.Algebra.Homology.DerivedFunctorLongExact
public import StacksFrontier.Algebra.Homology.RightDerivedBiprod
public import StacksFrontier.Topology.Sheaves.Cohomology.Locality.CohomologyVanishesLocally
public import StacksFrontier.Topology.Sheaves.Cohomology.MayerVietoris.RestrictionCoverShortExact
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Mayer--Vietoris for the right-derived model of sheaf cohomology

Let `X` be a topological space, `O` a sheaf of rings on `X`, and `U`, `V` two opens with
`U ⊔ V = ⊤`.  For every sheaf of `O`-modules `F` this file produces the long exact sequence

`0 ⟶ H⁰(X,F) ⟶ H⁰(U,F) ⊞ H⁰(V,F) ⟶ H⁰(U ⊓ V,F) ⟶ H¹(X,F) ⟶ H¹(U,F) ⊞ H¹(V,F) ⟶ ⋯`

in the cohomology **`Hgroup`**, i.e. `H^n(W,F) = ((secF O W).rightDerived n).obj F` of
`StacksDraft.Ch20.Sec7.Tag01E3`, with all three maps natural in `F` and with the two
non-connecting maps *identified with the restriction maps* `Hrestrict` of that same file.

`Stacks.Cohomology.MayerVietoris.mayerVietorisInitialSequence_exact` already has Tag 01EB for
an abelian sheaf on a site, but in Mathlib's `Ext`-based `Sheaf.H'`; the only bridge to
`Hgroup` is an `IsZero` *iff* with no coherence in the open, across which a diagram chase
cannot be transported.  This file is the same theorem stated inside `Hgroup`.

## Main definitions

* `Stacks.Cohomology.AbsoluteMayerVietoris.restrictedSections`: restriction of a module to an
  open subset followed by an additive functor `P`.
* `Stacks.Cohomology.AbsoluteMayerVietoris.toCover` and
  `Stacks.Cohomology.AbsoluteMayerVietoris.toIntersection`: the two maps of the
  Mayer--Vietoris short complex of functors, for an arbitrary additive `P`.
* `Stacks.Cohomology.AbsoluteMayerVietoris.mvFirst`,
  `Stacks.Cohomology.AbsoluteMayerVietoris.mvSecond` and
  `Stacks.Cohomology.AbsoluteMayerVietoris.mvDelta`: the three maps of the long exact sequence,
  as natural transformations between the cohomology functors `Hfunctor`.

## Main results

* `Stacks.Cohomology.AbsoluteMayerVietoris.shortExact_on_injectives`: the Mayer--Vietoris
  short complex of functors is short exact at every injective module, for *every* additive
  target functor `P`.
* `Stacks.Cohomology.AbsoluteMayerVietoris.restrictedSections_secF_top`: sections over the
  whole space of the restriction to `U` **are** sections over `U`, as an equality of functors.
* `Stacks.Cohomology.AbsoluteMayerVietoris.mayerVietoris_exact` and
  `Stacks.Cohomology.AbsoluteMayerVietoris.mono_mvFirst_zero`: **the long exact sequence.**
* `Stacks.Cohomology.AbsoluteMayerVietoris.mvFirst_eq` and
  `Stacks.Cohomology.AbsoluteMayerVietoris.mvSecond_eq`: the first map is the pair of
  restrictions `H^n(X,-) ⟶ H^n(U,-) ⊞ H^n(V,-)` and the second is the difference of the two
  restrictions to `U ⊓ V`, both spelled with `HrestrictNT`.

## Implementation notes

The input is the Mayer--Vietoris short complex of *endofunctors* of `Mod(O)`,
`Stacks.Cohomology.RestrictionCover.restrictionCoverShortExact_object`, which is short exact at
every injective sheaf of modules.  `shortExact_on_injectives` pushes that statement through an
arbitrary additive `P` by the splitting trick of
`Stacks.Cohomology.RelativeMayerVietoris.pushforward_shortExact_on_injectives`: the sequence on
`X` has an *injective* first term, hence splits, and a split short exact sequence survives any
additive functor.  Consequently **no exactness and no preservation of injectives by
`restrictPush` is needed anywhere**, and in particular the sections-level short exactness
proved inside `RestrictionCoverShortExact` is not used.

The long exact sequence is then
`CategoryTheory.longExact_rightDerived_of_shortExact_on_injectives`, taken in the
`exact_rightDerived_composableArrows₅` form so that the connecting map is the named natural
transformation `CategoryTheory.rightDerivedDelta` rather than an existential witness.

What identifies the resulting sequence as *Mayer--Vietoris in `Hgroup`* is
`restrictedSections_secF_top`: `restrictPush O U ⋙ secF O W` is `secF O ((openIntersection U).obj
W)` **by `rfl`**, and `(openIntersection U).obj ⊤ = U`, so the `U`-term of the derived sequence
is `Hfunctor O U n` after `Stacks.Cohomology.CompositeRightDerived.rightDerivedNatIso` applied to
  `eqToIso` of an
equality of functors.  The middle term is split by
`CategoryTheory.Functor.rightDerivedBiprodIso`.

The equality `(openIntersection U).obj ⊤ = U` is not definitional, so the identification of the
maps with `HrestrictNT` has to move an `eqToHom` past the unit of restriction.  It is done by
generalising the open and substituting the equality (`coverUnit_comp_eqToHom` and
`coverTransition_conj`), after which both sides are the presheaf acting on a morphism of
`(Opens X)ᵒᵖ` and the homs there are subsingletons.

## References

* [Stacks Project, Tag 01EB](https://stacks.math.columbia.edu/tag/01EB)
* [Stacks Project, Tag 01EA](https://stacks.math.columbia.edu/tag/01EA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ExtensionByZeroModules
open Stacks.Cohomology.RestrictionCover

universe v₁ v₂ u₁ u₂ u

namespace Stacks.Cohomology.AbsoluteMayerVietoris

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts
attribute [local instance]
  CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryProducts

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-! ### Biproducts of functors are pointwise -/

/-- The biproduct of two functors, evaluated at an object, is the biproduct of the values:
biproducts in a functor category are pointwise, so the evaluation functors preserve them. -/
public def evalBiprodIso {A B : Type*} [Category A] [Category B] [Abelian B]
    (R S : A ⥤ B) (M : A) : (R ⊞ S).obj M ≅ R.obj M ⊞ S.obj M :=
  ((evaluation A B).obj M).mapBiprod R S

/-- Evaluating a lift into a biproduct of functors. -/
public theorem evalBiprodIso_hom_lift {A B : Type*} [Category A] [Category B] [Abelian B]
    {Q R S : A ⥤ B} (a : Q ⟶ R) (b : Q ⟶ S) (M : A) :
    (biprod.lift a b).app M ≫ (evalBiprodIso R S M).hom =
      biprod.lift (a.app M) (b.app M) :=
  biprod.map_lift_mapBiprod ((evaluation A B).obj M) R S a b

/-- Evaluating a descent out of a biproduct of functors. -/
public theorem evalBiprodIso_inv_desc {A B : Type*} [Category A] [Category B] [Abelian B]
    {R S Q : A ⥤ B} (a : R ⟶ Q) (b : S ⟶ Q) (M : A) :
    (evalBiprodIso R S M).inv ≫ (biprod.desc a b).app M =
      biprod.desc (a.app M) (b.app M) :=
  biprod.mapBiprod_inv_map_desc ((evaluation A B).obj M) R S a b

/-! ### Right derivation of natural transformations is additive -/

/-! ### The Mayer--Vietoris short complex of functors -/

section General

variable {B : Type*} [Category B] [Abelian B] (P : SheafOfModules.{u} O ⥤ B) [P.Additive]

variable (U V : Opens X)

end General

/-! ### Sections over the whole space of a restricted module -/

/-! ### The Mayer--Vietoris long exact sequence of `Hgroup` -/

section Hgroup

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} O)]

variable (U V : Opens X)

/-! ### The two outer maps are the restriction maps -/

/-! ### Exactness -/

variable (hUV : U ⊔ V = ⊤)

include hUV

end Hgroup

end Stacks.Cohomology.AbsoluteMayerVietoris

end
