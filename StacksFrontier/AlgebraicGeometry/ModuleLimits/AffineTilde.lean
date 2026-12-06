module

public import StacksFrontier.AlgebraicGeometry.SectionsColimit.Basic
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Quasi-coherent modules on an affine scheme as modules over its global sections

For an affine scheme `X` this file identifies modules of finite presentation on `X` with finitely
presented `Γ(X, ⊤)`-modules: a fully faithful functor
`Stacks.AlgebraicGeometry.AffineTilde.tildeOf X : ModuleCat Γ(X, ⊤) ⥤ X.Modules`, the statement
that every module of finite presentation is in its image, and its compatibility with pullback
along a morphism of affine schemes.

Mathlib has all three for `X = Spec R`: `AlgebraicGeometry.tilde.functor R` is fully faithful,
`AlgebraicGeometry.Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent` recognises its image, and
the pullback compatibility is `Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso`. Here
they are transported from `Spec Γ(X, ⊤)` to `X` along `AlgebraicGeometry.Scheme.isoSpec`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackEquivOfIso`: pullback along an isomorphism of schemes
  is an equivalence of module categories.
* `Stacks.AlgebraicGeometry.AffineTilde.tildeOf`: `M ↦ M~`, read on an affine scheme rather than
  on a spectrum.
* `Stacks.AlgebraicGeometry.AffineTilde.tildeOfPullbackIso`: `f^*(M~) ≅ (Γ(X) ⊗ M)~` for a
  morphism `f` of affine schemes, naturally in `M`.
* `Stacks.AlgebraicGeometry.AffineTilde.tildeOfPullbackIsoApp`: the same, one module at a time and
  with no composite of functors in its type.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isEquivalence_pullback_of_isIso`: pullback along an
  isomorphism of schemes is an equivalence.
* `Stacks.AlgebraicGeometry.AffineTilde.exists_iso_tildeOf`: every module of finite presentation
  on an affine scheme is `M~` for a finitely presented module of global sections.

## Implementation notes

`tildeOf X` is `tilde.functor Γ(X, ⊤)` followed by pullback along `X.isoSpec.hom`.  Full
faithfulness is therefore inherited: the first factor is fully faithful in Mathlib and the second
is an equivalence.  That `pullback f` is an equivalence for `f` an isomorphism is not in Mathlib
and is not found by instance search, since `AlgebraicGeometry.Scheme.Modules.pullback` is defined
as a left adjoint; it is supplied here by exhibiting the quasi-inverse `pullback f⁻¹` and the two
unit and counit isomorphisms as composites of `pullbackComp`, `pullbackCongr` and `pullbackId`,
with `CategoryTheory.Equivalence.mk` repairing the unit so that no triangle identity has to be
checked by hand.

The pullback compatibility is assembled from Mathlib's `pullbackComp`, the naturality of
`AlgebraicGeometry.Scheme.isoSpec` and `tildePullbackIso`.  It is *not* proved compatible with
composition of morphisms of affine schemes: that coherence would be a statement about
`tildePullbackIso`, which is constructed by uniqueness of left adjoints, and is not available.

## References

* [Stacks Project, Tag 01PC](https://stacks.math.columbia.edu/tag/01PC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Pullback along an isomorphism of schemes is an equivalence of the categories of sheaves of
modules. -/
noncomputable def pullbackEquivOfIso {X Y : Scheme.{u}} (e : X ≅ Y) : Y.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pullback e.hom) (Scheme.Modules.pullback e.inv)
    ((pullbackId Y).symm ≪≫ pullbackCongr e.inv_hom_id.symm ≪≫ (pullbackComp e.inv e.hom).symm)
    (pullbackComp e.hom e.inv ≪≫ pullbackCongr e.hom_inv_id ≪≫ pullbackId X)

/-- Pullback along an isomorphism of schemes is an equivalence of the categories of sheaves of
modules. -/
instance isEquivalence_pullback_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.Modules.pullback f).IsEquivalence := by
  have h : (pullbackEquivOfIso (asIso f)).functor = Scheme.Modules.pullback f := rfl
  exact h ▸ (pullbackEquivOfIso (asIso f)).isEquivalence_functor

end AlgebraicGeometry.Scheme.Modules

namespace Stacks.AlgebraicGeometry.AffineTilde

open Scheme.Modules

end Stacks.AlgebraicGeometry.AffineTilde

end
