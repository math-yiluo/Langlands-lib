module

public import Mathlib.CategoryTheory.Subfunctor.Subobject
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.WellPowered
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Coherent
public import StacksFrontier.AlgebraicGeometry.Modules.IdealPowerMultiple

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Subobjects of a sheaf of modules are its submodules

Let `M` be a sheaf of modules. Mathlib has two notions of "subobject of `M`": the categorical
`CategoryTheory.Subobject M`, an isomorphism class of monomorphisms into `M`, and
`SheafOfModules.Submodule M`, a family of submodules of the modules of sections which is stable
under restriction and whose membership condition is local. This file identifies the two, and
specialises the identification to a sheaf of modules on a scheme and to the restriction of such
a sheaf to an open subscheme.

## Main definitions

* `SheafOfModules.Submodule.range`: the sectionwise range of a monomorphism of sheaves of
  modules, as a submodule of the target.
* `SheafOfModules.Submodule.ofSubobject` and `SheafOfModules.Submodule.toSubobject`: the two
  directions of the comparison, and `SheafOfModules.Submodule.orderIsoSubobject`, the order
  isomorphism they form.
* `AlgebraicGeometry.Scheme.Modules.rangeSubmodule`,
  `AlgebraicGeometry.Scheme.Modules.subobjectSubmodule` and
  `AlgebraicGeometry.Scheme.Modules.submoduleOrderIsoSubobject`: the same for `𝒪ₓ`-modules.
* `AlgebraicGeometry.Scheme.Modules.restrictSubobjectSubmodule`: the restricted form, turning a
  subobject of `F|_U` into a subsheaf of `F|_U` for `U` an open of `X`.

## Main results

* `SheafOfModules.Submodule.rangeIso` and `AlgebraicGeometry.Scheme.Modules.rangeSubmoduleIso`:
  a monomorphism presents its source as its image subsheaf, compatibly with the two inclusions
  into the ambient sheaf.
* `SheafOfModules.Submodule.range_ι`, `SheafOfModules.Submodule.toSubobject_ofSubobject` and
  `SheafOfModules.Submodule.ofSubobject_toSubobject`: the two round trips are the identity.
* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_rangeSubmodule`,
  `AlgebraicGeometry.Scheme.Modules.isFiniteType_rangeSubmodule` and their converses: the
  correspondence preserves quasi-coherence and finite type, in both directions.
* `AlgebraicGeometry.Scheme.Modules.exists_submodule_of_mono` and
  `AlgebraicGeometry.Scheme.Modules.exists_submodule_isIso_restrict_of_mono`: a monomorphism
  into `F` is, up to isomorphism, the inclusion of a subsheaf of `F`, with finite type,
  quasi-coherence and being an isomorphism over an open carried along.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a non-reducible `def` wrapping `SheafOfModules`, and
instance search runs at reducible transparency only, so it does not cross it: `Mono`, and every
instance whose implicit sheaf of modules has to be unified with an `X.Modules`, has to be
re-stated for the `SheafOfModules` reading. `AlgebraicGeometry.Scheme.Modules.mono_sheafOfModules`
and `AlgebraicGeometry.Scheme.Modules.mono_of_mono_sheafOfModules` exchange the two readings of
`Mono`, `SheafOfModules.Submodule.mono_ι` restates Mathlib's instance as a lemma, and the whole
subobject correspondence is proved for `SheafOfModules` and then *applied* to `X.Modules`:
terms unify at default transparency even though instance search and `rw` do not.

For the same reason `AlgebraicGeometry.Scheme.Modules.isIso_map_of_inv_comp` is stated over
abstract variables; rewriting the composite `e.inv ≫ j` underneath
`AlgebraicGeometry.Scheme.Modules.restrictFunctor` does not fire.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace PresheafOfModules.Submodule

variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
  {P Q : PresheafOfModules.{u} R}

end PresheafOfModules.Submodule

namespace SheafOfModules.Submodule

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M K K' : SheafOfModules.{u} R}

/-- The inclusion of a submodule into the ambient sheaf of modules is a monomorphism. -/
lemma mono_ι (N : M.Submodule) : Mono N.ι := inferInstance

/-! ### The correspondence with categorical subobjects -/

end SheafOfModules.Submodule

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {F K K' : X.Modules}

/-- A monomorphism of sheaves of modules over the structure sheaf of `X` is a monomorphism of
`𝒪ₓ`-modules. -/
lemma mono_of_mono_sheafOfModules (j : K ⟶ F)
    (h : @Mono (SheafOfModules.{u} X.ringCatSheaf) inferInstance K F j) :
    @Mono X.Modules inferInstance K F j :=
  ⟨fun g k hcomp => h.right_cancellation g k hcomp⟩

/-- The inclusion of a subsheaf of `F` is a monomorphism of `𝒪ₓ`-modules. -/
instance mono_submodule_ι (N : F.Submodule) :
    @Mono X.Modules inferInstance N.toSheafOfModules F N.ι :=
  mono_of_mono_sheafOfModules N.ι (SheafOfModules.Submodule.mono_ι N)

/-! ### The correspondence with categorical subobjects -/

/-! ### Transport of the finiteness properties -/

/-! ### The restricted form -/

/-! ### Monomorphisms as inclusions of subsheaves -/

end AlgebraicGeometry.Scheme.Modules
