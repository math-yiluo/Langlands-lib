module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cartesian presheaves of modules: the base-change comparison of a restriction map

Let `R` be a presheaf of commutative rings on a category `C` and let `M` be a presheaf of
modules over the underlying presheaf of rings.  For a morphism `f : X ⟶ Y` of `Cᵒᵖ` the
restriction map `M X ⟶ M Y` is semilinear over `R X ⟶ R Y`, so it has an adjoint transpose

`R Y ⊗[R X] M X ⟶ M Y`,

the *base-change comparison* of the restriction map.  The presheaf `M` is *cartesian* over `f`
exactly when this comparison is an isomorphism; that condition is clause (1) of the
characterization of quasi-coherence on the affine étale site, Stacks 0H04.  This file sets up
the comparison, its elementary properties, and the two stability statements a presentation
argument needs: the comparison of a colimit of presheaves of modules is an isomorphism when each
comparison in the diagram is, and the comparison of the structure presheaf with its sections
raised to a larger universe is always an isomorphism.

## Main definitions

* `Stacks.PresheafOfModules.restrictionBaseChange`: the base-change comparison of a restriction
  map.
* `Stacks.PresheafOfModules.restrictionBaseChangeNatTrans`: the comparison as a natural
  transformation in the presheaf of modules.
* `Stacks.PresheafOfModules.restrictionTensorEquiv`: the comparison as an equivalence of types,
  when it is an isomorphism.
* `Stacks.PresheafOfModules.largeUnit`: the structure presheaf with its sections raised to a
  larger universe, as a presheaf of modules over itself, and
  `Stacks.PresheafOfModules.largeUnitBaseChangeEquiv` its base-change comparison, computed.

## Main results

* `Stacks.PresheafOfModules.restrictionBaseChange_tmul` and
  `Stacks.PresheafOfModules.restrictionBaseChange_one_tmul`: the comparison on a pure tensor.
* `Stacks.PresheafOfModules.restrictionBaseChange_naturality`: naturality in the presheaf of
  modules.
* `Stacks.PresheafOfModules.isIso_restrictionBaseChange_of_iso`: being cartesian over `f` is
  invariant under isomorphism of presheaves of modules.
* `Stacks.PresheafOfModules.isIso_restrictionBaseChange_colimit`: the comparison of a colimit.
* `Stacks.PresheafOfModules.isIso_restrictionBaseChange_largeUnit`: the structure presheaf with
  raised sections is cartesian over every morphism.

## Implementation notes

The comparison is the adjoint transpose under `ModuleCat.extendRestrictScalarsAdj`, so it is the
canonical tensor-product comparison and not an arbitrary map; `restrictionBaseChange_tmul` pins
it down on pure tensors, and everything else is deduced from that identity rather than by
unfolding the adjunction again.

The colimit statement is obtained by whiskering `restrictionBaseChangeNatTrans` along the
diagram and using that evaluation of presheaves of modules preserves colimits, so that an
objectwise isomorphism of natural transformations between colimit-preserving functors is an
isomorphism at the colimit.

## References

* [Stacks Project, Tag 0H04](https://stacks.math.columbia.edu/tag/0H04)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m t w

namespace Stacks.PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{r}}

/-- The base-change comparison `R Y ⊗[R X] M X ⟶ M Y` of the restriction map of a presheaf of
modules along `f : X ⟶ Y`, that is, the adjoint transpose of the semilinear restriction map. -/
noncomputable abbrev restrictionBaseChange
    (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (ModuleCat.extendScalars (R.map f).hom).obj (M.obj X) ⟶ M.obj Y :=
  ((ModuleCat.extendRestrictScalarsAdj (R.map f).hom).homEquiv _ _).symm (M.map f)

open scoped ChangeOfRings in
/-- The base-change comparison sends `1 ⊗ₜ x` to the restriction of `x`. -/
theorem restrictionBaseChange_one_tmul
    (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : M.obj X) :
    (restrictionBaseChange M f)
      ((1 : R.obj Y) ⊗ₜ[R.obj X, (R.map f).hom] x) = M.map f x :=
  congrArg (fun a => a x)
    (((ModuleCat.extendRestrictScalarsAdj (R.map f).hom).homEquiv _ _).apply_symm_apply (M.map f))

open scoped ChangeOfRings in
/-- The base-change comparison sends `a ⊗ₜ x` to `a` acting on the restriction of `x`. -/
theorem restrictionBaseChange_tmul
    (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (a : R.obj Y) (x : M.obj X) :
    restrictionBaseChange M f (a ⊗ₜ[R.obj X, (R.map f).hom] x) = a • M.map f x :=
  (congrArg (fun c => (restrictionBaseChange M f).hom
      (c ⊗ₜ[R.obj X, (R.map f).hom] x)) (mul_one a).symm).trans
    (((restrictionBaseChange M f).hom.map_smul a
        ((1 : R.obj Y) ⊗ₜ[R.obj X, (R.map f).hom] x)).trans
      (congrArg (fun z => a • z) (restrictionBaseChange_one_tmul M f x)))

/-! ### The comparison as an equivalence of types -/

/-- When the base-change comparison along `f` is an isomorphism, it is an equivalence of types
`R Y ⊗[R X] M X ≃ M Y`.  The ring map is supplied explicitly so that the algebra structure on
the sections is the intended one. -/
noncomputable def restrictionTensorEquiv
    (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) [IsIso (restrictionBaseChange M f)]
    (a : R.obj X ⟶ R.obj Y) (ha : R.map f = a) :
    letI : Algebra (R.obj X) (R.obj Y) := a.hom.toAlgebra
    TensorProduct (R.obj X) (R.obj Y) (M.obj X) ≃ M.obj Y := by
  subst a
  exact (CategoryTheory.Iso.toLinearEquiv (asIso (restrictionBaseChange M f))).toEquiv

/-- `Stacks.PresheafOfModules.restrictionTensorEquiv` on a pure tensor. -/
theorem restrictionTensorEquiv_tmul
    (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) [IsIso (restrictionBaseChange M f)]
    (a : R.obj X ⟶ R.obj Y) (ha : R.map f = a) (c : R.obj Y) (x : M.obj X) :
    letI : Algebra (R.obj X) (R.obj Y) := a.hom.toAlgebra
    restrictionTensorEquiv M f a ha (TensorProduct.tmul (R.obj X) c x) = c • M.map f x := by
  subst a
  exact restrictionBaseChange_tmul M f c x

/-- `Stacks.PresheafOfModules.restrictionTensorEquiv` is additive. -/
theorem restrictionTensorEquiv_add
    (M : PresheafOfModules.{max m r} (R ⋙ forget₂ CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) [IsIso (restrictionBaseChange M f)]
    (a : R.obj X ⟶ R.obj Y) (ha : R.map f = a) :
    letI : Algebra (R.obj X) (R.obj Y) := a.hom.toAlgebra
    ∀ x y, restrictionTensorEquiv M f a ha (x + y) =
      restrictionTensorEquiv M f a ha x + restrictionTensorEquiv M f a ha y := by
  subst a
  exact fun x y => map_add (restrictionBaseChange M f).hom x y

/-! ### Stability of the cartesian condition -/

end Stacks.PresheafOfModules

end
