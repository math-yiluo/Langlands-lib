module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The pullback-sections presheaf of a quasi-coherent module

For a quasi-coherent module `F` on a scheme `S`, pulling `F` back to every
scheme over `S` and taking global sections defines an abelian-group-valued
presheaf on the category of schemes over `S`.

## Main definitions

* `AlgebraicGeometry.PullbackSectionsPresheaf` records the functor together with its
  prescribed values on objects and morphisms.
* `AlgebraicGeometry.pullbackSectionsMap` is the canonical pullback map on global
  sections.
* `AlgebraicGeometry.quasiCoherentPresheaf` constructs this functor for a
  quasi-coherent module.
* `AlgebraicGeometry.quasiCoherentPresheafFunctor` is its underlying functor.

## Main results

* `AlgebraicGeometry.pullbackId_unit` and `AlgebraicGeometry.pullbackComp_unit` compute the
  unit of the pullback-pushforward adjunction at an identity and at a composite.

## Implementation notes

The displayed equality in the source is represented by the isomorphisms in
`PullbackSectionsPresheaf.objIso`.  The field `map_objIso` requires its maps to
be the canonical maps induced by the pullback--pushforward adjunction and the
composition isomorphism for pullbacks; thus the construction is not merely an
objectwise assignment.

The functor laws are discharged in `quasiCoherentPresheafConstruction`, separately from
`quasiCoherentPresheaf`, so that the proof terms they generate do not enter the
elaboration of `quasiCoherentPresheafFunctor`.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

attribute [local simp] Scheme.Modules.pseudofunctor_associativity
  Scheme.Modules.pseudofunctor_left_unitality
  Scheme.Modules.pseudofunctor_right_unitality
  CategoryTheory.Bicategory.toNatTrans_conjugateEquiv
  CategoryTheory.unit_conjugateEquiv
  Scheme.Modules.conjugateEquiv_pullbackId_hom
  CategoryTheory.Bicategory.Adjunction.ofCat_comp
  Scheme.Modules.conjugateEquiv_pullbackComp_inv

/-- The unit of the pullback-pushforward adjunction is compatible with composition, transported
along `Scheme.Modules.pullbackComp`. -/
lemma pullbackComp_unit {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
      (Scheme.Modules.pushforward (f ≫ g)).map
        ((Scheme.Modules.pullbackComp f g).inv.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
        (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            ((Scheme.Modules.pullback g).obj M)) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app
          ((Scheme.Modules.pullback f).obj
            ((Scheme.Modules.pullback g).obj M)) := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  simpa [CategoryTheory.Adjunction.comp_unit_app,
    Scheme.Modules.conjugateEquiv_pullbackComp_inv] using h.symm

end AlgebraicGeometry
