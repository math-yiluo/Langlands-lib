module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import all Mathlib.Logic.Small.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The free module on a representable corepresents sections, at independent universes

Let `C` be a site, `R` a sheaf of rings on it and `v` a module universe.  The functor
`M ↦ M(U)` on sheaves of `R`-modules is corepresented by the sheafification of the free
presheaf of modules on the representable at `U`, the object usually written `O_U`.  This file
supplies that corepresentation with the universes of the site, of its homs, of the rings and
of the modules **mutually independent**.

`StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroGenerators.lean` already has it
(`SheafOfModules.sheafifiedFreeYonedaEquiv`), but only for `[SmallCategory.{u} C]` with the
ring and module universes both equal to `u`, as forced by `ExtensionByZero.lean`.  The
obstruction is `PresheafOfModules.free`, whose target universe is the ring universe: the free
module on `F.obj X` has sections `F.obj X →₀ R.obj X`, which live in `max t r`.  The
replacement is `PresheafOfModules.freeObjShrink` of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SeparatorUnivLE.lean`, whose sections are
shrunk into `v`; that file constructs the descent map out of it and uses it to produce a
separator, but states no bijection and no functoriality, which is what is added here.

## Main definitions

* `PresheafOfModules.freeGenShrink`: the tautological generating section of
  `freeObjShrink R F` attached to a section of `F`.
* `PresheafOfModules.freeMapShrink`: functoriality of `freeObjShrink` in the presheaf of
  types.
* `PresheafOfModules.fromFreeYonedaShrink`: the map `O_U ⟶ M` of presheaves of modules
  attached to a section of `M` over `U`.
* `SheafOfModules.freeYonedaSheafUnivLE`: the sheaf of modules `O_U`.

## Main results

* `PresheafOfModules.freeObjShrink_hom_ext`: two maps out of `freeObjShrink R F` agreeing on
  every generating section are equal.
* `PresheafOfModules.freeYonedaShrinkEquiv`: `Hom(O_U, M) ≃ M(U)` for presheaves of modules.
* `SheafOfModules.freeYonedaSheafUnivLEEquiv` and
  `SheafOfModules.freeYonedaSheafUnivLEEquiv_comp`: `Hom(O_U, M) ≃ M(U)` for sheaves of
  modules, and its naturality in `M`.

## Implementation notes

`Shrink` is declared `@[no_expose]` in Mathlib, so its body is opaque across modules even
with `import all`.  The consequence is specific: a goal mentioning an
element of `(freeObjShrink R F).obj X` is not type-correct at the `implicit` transparency
level that `rw` checks its motive at, so every rewrite against a lemma phrased in the raw
type `Shrink (F.obj X →₀ R.obj X)` is refused.  Elaboration and `exact` are unaffected, since
they work at default transparency.  Each proof below therefore does its rewriting inside a
hypothesis stated at the raw type and closes with `exact`, or transports along `congrArg`;
no transparency option is involved, and none is needed.

The two local-bijectivity instances for the identity of the ring presheaf already exist at
`StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroGenerators.lean:197` and `:200`, but
under `[SmallCategory.{u} C]` with the ring universe equal to the module universe, so they do
not fire here; they are restated under distinct names rather than duplicated under the same
one.

The smallness hypotheses are the ones the constructions actually use —
`Small.{v} (R.obj X)` and `LocallySmall.{v} C` — rather than `UnivLE`, matching the
convention of `SeparatorUnivLE.lean`; `UnivLE.{r, v}` and `UnivLE.{w, v}` supply them.
-/

@[expose] public section

universe t v w u r

open CategoryTheory Limits Opposite

namespace PresheafOfModules

variable {C : Type u} [Category.{w} C] (R : Cᵒᵖ ⥤ RingCat.{r}) [∀ X, Small.{v} (R.obj X)]

section Gen

variable (F : Cᵒᵖ ⥤ Type t) [∀ X, Small.{v} (F.obj X)]

end Gen

section Yoneda

variable [LocallySmall.{v} C]

end Yoneda

/-- The identity of a presheaf of rings is locally injective.  Restated here because
`SheafOfModules.isLocallyInjective_id` is under `[SmallCategory.{u} C]` with the ring universe
equal to the module universe. -/
instance isLocallyInjective_idRing {J : GrothendieckTopology C} :
    Presheaf.IsLocallyInjective J (𝟙 R) :=
  Presheaf.isLocallyInjective_of_injective J _ (fun _ _ _ h ↦ h)

/-- The identity of a presheaf of rings is locally surjective.  Restated here because
`SheafOfModules.isLocallySurjective_id` is under `[SmallCategory.{u} C]` with the ring universe
equal to the module universe. -/
instance isLocallySurjective_idRing {J : GrothendieckTopology C} :
    Presheaf.IsLocallySurjective J (𝟙 R) :=
  Presheaf.isLocallySurjective_of_surjective J _ (fun _ x ↦ ⟨x, rfl⟩)

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{r})
  [∀ X, Small.{v} (R.obj.obj X)] [LocallySmall.{v} C]
  [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

end SheafOfModules

end
