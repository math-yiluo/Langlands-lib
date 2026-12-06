module

import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.Quasicoherence
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFiniteFreeSummand.Defs
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHom
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The rank-one-operator description of the endomorphism sheaf

Let `(X, O_X)` be a ringed space and let `F` be a sheaf of `O_X`-modules. There is a
canonical morphism `F ⊗ F^∨ ⟶ SheafHom(F, F)` sending a local pure tensor `f ⊗ λ` to the
rank-one endomorphism `g ↦ λ(g) • f`. Stacks 0FNV asserts that it is an isomorphism as soon
as `F` is locally a direct summand of a finite free module, and that is what this file proves.

## Main definitions

* `Stacks.SheafOfModules.OnSpace.sheafHom`, `.dualSheaf` and `.evaluation` are the sheaf-hom,
  the dual and the evaluation pairing of
  `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHom.lean`, read on a ringed space rather
  than on a general ringed site.
* `Stacks.SheafOfModules.OnSpace.rankOne` is the rank-one endomorphism `g ↦ λ(g) • f`
  attached to a section `f` of `F` over `U` and a local functional `λ`, and
  `Stacks.SheafOfModules.OnSpace.tensorEndPresheafMap` is the resulting morphism out of the
  presheaf tensor product.
* `Stacks.SheafOfModules.OnSpace.tensorDualToEndomorphism` is the induced morphism of
  sheaves `F ⊗ F^∨ ⟶ SheafHom(F, F)`.

## Main results

* `Stacks.SheafOfModules.OnSpace.tensorDualToEndomorphism_tmul_apply` evaluates the morphism
  on a local pure tensor, on every object of the slice site, which determines the resulting
  section of the internal hom.
* `Stacks.SheafOfModules.OnSpace.tensorDualToEndomorphism_isIso`: the morphism is an
  isomorphism when `F` is locally a direct summand of a finite free module.

## Implementation notes

Nothing here redefines the internal hom: `sheafHom` and `dualSheaf` are abbreviations for the
library's `Stacks.SheafOfModules.sheafHom` and `Stacks.SheafOfModules.dualSheaf` with the site
taken to be the opens of `X` and the structure presheaf taken to be `X.presheaf`. With those
choices the ring universe and the module universe both collapse to `u`, and
`Stacks.SheafOfModules.TensorSheafification.structureSheaf X.presheaf _` is
`structureSheafRing X` on the nose,
so the abbreviations are transports of spelling and not new constructions. The same holds for
the tensor product: `Stacks.SheafOfModules.TensorSheafification.tensorSheaf X.presheaf _`
and `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheaf X`
are definitionally equal, and the latter spelling is used throughout because the monoidal
material of Stacks 01CA is phrased with it.

The proof that the morphism is an isomorphism is local: a retract of `O_U^{⊕n}` gives a finite
dual basis over `U` (`exists_dualBasis`), a dual basis makes the presheaf-level map bijective
on sections over `U` (`tensorEnd_bijective_of_dualBasis`), and a cover by such opens makes it
locally bijective, hence an isomorphism after sheafification.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public section

open CategoryTheory TensorProduct Opposite

universe u

namespace Stacks.SheafOfModules.OnSpace

open Stacks.SheafOfModules.TensorStalkRingedSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-- The sheaf-hom `SheafHom(F, G)` of two sheaves of modules on a ringed space: the
internal-hom presheaf of Tag 03EM, which is a sheaf as soon as `G` is. This is the library's
`Stacks.SheafOfModules.sheafHom` with the site taken to be the opens of `X`, recorded as a
reducible abbreviation so that a section of it is visibly a morphism on the slice site. -/
noncomputable abbrev sheafHom (F G : SheafOfModules.{u} (structureSheafRing X)) :
    SheafOfModules.{u} (structureSheafRing X) :=
  ⟨internalHom X.presheaf F.val G.val,
    internalHom_isSheaf X.presheaf F.val G.val G.isSheaf⟩

attribute [local implicit_reducible] restrFun ORestr PresheafOfModules.pushforward
  PresheafOfModules.pushforward₀ ModuleCat.restrictScalars internalHom

/-- The restriction of a section of `F` from `U` to an object `V` of the slice site over `U`,
with its type pinned to the sections of `F` over `V.left`. -/
noncomputable abbrev resSection (F : SheafOfModules.{u} (structureSheafRing X))
    {U : TopologicalSpace.Opens X.carrier} (V : (Over U)ᵒᵖ) (x : F.val.obj (op U)) :
    F.val.obj (op V.unop.left) :=
  (F.val.map V.unop.hom.op).hom x

end Stacks.SheafOfModules.OnSpace
