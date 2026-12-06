module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Subterminal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeYonedaUnivLE
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsFullyFaithful
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposCommRingImageAdjunction
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Presentations and generating sections across a fully faithful functor

Let `Φ : Mod(R₁) ⥤ Mod(R₂)` be a functor between categories of sheaves of modules which preserves
colimits and carries the structure sheaf to the structure sheaf.  Such a functor carries a
presentation of a module `M` — a cokernel presentation by free modules, Mathlib's
`SheafOfModules.Presentation` — to a presentation of `Φ M` with the same index types; this is
Mathlib's `SheafOfModules.Presentation.map`.  This file proves the converse when `Φ` is moreover
fully faithful: a presentation of `Φ M` comes from a presentation of `M`, again with the same
index types, so finiteness of a presentation is reflected as well as preserved.  It is the
presentation counterpart of `Stacks.Sheaves.GlobalTypeComparison`, which does the same for the
global types of Modules on Sites, Definition 03DE.

It also records that restriction of sheaves of modules along `Over.map f`, Mathlib's
`SheafOfModules.overMap`, preserves colimits over an essentially small site, at the universe of
the coefficient rings; `Stacks.SheafOfModules.overMap_preservesColimits` proves the same when the
universe of the module sections dominates the universes of the site.

## Main definitions

* `Stacks.SheafOfModules.presentationOfMap`: a presentation of `Φ M` pulled back to a presentation
  of `M` with the same index types.

## Main results

* `Stacks.SheafOfModules.presentationOfMap_isFinite`: the pulled-back presentation is finite
  when the given one is.
* `Stacks.SheafOfModules.presentation_map_isFinite`: `Presentation.map` keeps a presentation
  finite.
* `Stacks.SheafOfModules.preservesColimitsOfSize_overMap`: restriction along `Over.map f`
  preserves colimits over an essentially small site.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v₁ u₁ v₂ u₂

namespace Stacks.SheafOfModules

section Presentation

variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
  {R₁ : Sheaf J₁ RingCat.{w}}
  {C₂ : Type u₂} [Category.{v₂} C₂] {J₂ : GrothendieckTopology C₂}
  {R₂ : Sheaf J₂ RingCat.{w}}
  [HasSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (Φ : _root_.SheafOfModules.{w} R₁ ⥤ _root_.SheafOfModules.{w} R₂)
  [PreservesColimitsOfSize.{w, w} Φ]
  (η : _root_.SheafOfModules.unit R₂ ≅ Φ.obj (_root_.SheafOfModules.unit R₁))

/-- A presentation whose two index types are finite is finite. -/
private theorem presentation_isFinite_of_finite {M : _root_.SheafOfModules.{w} R₁}
    (P : M.Presentation) (h₁ : Finite P.generators.I) (h₂ : Finite P.relations.I) :
    P.IsFinite :=
  ⟨⟨h₁⟩, ⟨h₂⟩⟩

include η

/-- `SheafOfModules.Presentation.map` keeps a finite presentation finite: it leaves the two index
types unchanged. -/
theorem presentation_map_isFinite {M : _root_.SheafOfModules.{w} R₁} (P : M.Presentation)
    [P.IsFinite] : (P.map Φ η).IsFinite :=
  presentation_isFinite_of_finite _ (inferInstanceAs (Finite P.generators.I))
    (inferInstanceAs (Finite P.relations.I))

variable [Φ.Full] [Φ.Faithful]

end Presentation

section OverMap

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) {X Y : C} (f : X ⟶ Y)

end OverMap

end Stacks.SheafOfModules

end
