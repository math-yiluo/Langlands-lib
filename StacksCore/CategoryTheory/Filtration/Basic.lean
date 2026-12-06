module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.CategoryTheory.Subobject.FactorThru
public import Mathlib.CategoryTheory.Subobject.Lattice
public import StacksCore.CategoryTheory.Subobject.Limits
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Filtered objects

Stacks 0121 defines, for an abelian category `𝒜`, a decreasing filtration on an object `A` as
a family `(F^nA)_{n ∈ ℤ}` of subobjects with `F^{n+1}A ⊆ F^nA`, the category `Fil(𝒜)` of
filtered objects, and the induced, quotient, finite, separated and exhaustive filtrations.

Mathlib's `CategoryTheory.Filtration X I` is a filtration on `X` indexed by an arbitrary
category `I`: a functor `I ⥤ MonoOver X`, so that the steps and their inclusions into `X` are
bundled together and functorial in the index. `CategoryTheory.FilteredObject C I` is the
category of filtered objects of an arbitrary category `C`, with `FilteredObject.Hom` the
morphisms `φ : A ⟶ B` together with the induced maps `F^iA ⟶ F^iB`. Stacks' decreasing
`ℤ`-filtrations are the case `I := ℤᵒᵖ`: for `h : n ≤ m` the arrow `opHomOfLE h : op m ⟶ op n`
is sent to the inclusion `F^mA ⟶ F^nA`. (The index category `ℤᵒᵈ` would serve equally well;
`FilteredObject.opEquivOd` passes between the two conventions.)

This file adds the Stacks-facing vocabulary on top of the Mathlib definitions.

* `Filtration.subobject F i : Subobject X` is the `i`-th step as a subobject, and
  `Filtration.antitone` is the decreasing condition of 0121(1). Conversely
  `Filtration.ofAntitone` turns an antitone family `ℤ → Subobject X` into a filtration.
* `FilteredObject.factors` and `FilteredObject.homMk'` are the two directions of 0121(3): a
  morphism `φ : A ⟶ B` of `C` is a morphism of filtered objects if and only if
  `φ(F^iA) ⊆ F^iB` for all `i`; `FilteredObject.exists_subobject_le` is the first direction in
  the language of the image functor `Subobject.exists`.
* `Filtration.pullback` and `Filtration.pushforward` are the induced filtration
  `F^nX = X ∩ F^nA` of 0121(5) and the quotient filtration `F^nY = π(F^nA)` of 0121(6),
  defined along an arbitrary morphism rather than only a monomorphism or an epimorphism.
* `Filtration.HasInter`, `Filtration.HasUnion`, `Filtration.IsSeparated` and
  `Filtration.IsExhaustive` are 0121(8)-(9), phrased in the lattice `Subobject X`; finiteness,
  0121(7), lives in `StacksCore.CategoryTheory.Filtration.Finite`.
* `Filtration.step` is the inclusion `F^iX ⟶ F^jX` along an index arrow `i ⟶ j`;
  `FilteredObject.eval i` is the functor `A ↦ F^iA`; `FilteredObject.pullbackObj`/`pullbackHom`
  and `pushforwardObj`/`pushforwardHom` package the induced and quotient filtrations of 0121(5),(6)
  as filtered objects with their canonical morphisms.
* `Filtration.reindex` and `FilteredObject.reindex` reindex along a functor of index
  categories; `FilteredObject.reindexEquivalence` does so along an equivalence.
* `FilteredObject.forgetAdjOfTop` and `ofBotAdjForget` are the adjunctions `ofBot ⊣ forget ⊣ ofTop`
  with the trivially filtered objects `ofTop W` (steps `W`) and `ofBot W` (steps `⊥`, when `C` has
  an initial object with mono initial morphisms); hence the forgetful functor preserves all
  colimits and, under that hypothesis, all limits, in particular epimorphisms and monomorphisms,
  and being faithful it reflects both. This is the remark after 0121: a morphism of filtered
  objects is a monomorphism (epimorphism) if and only if its underlying morphism is
  (`forget.mono_map_iff_mono`, `forget.epi_map_iff_epi`); `mono_of_mono_hom` and `epi_of_epi_hom`
  are the reflection direction spelled on `f.hom`.
* `FilteredObject.isIso_iff` and `isIso_iff_isStrictHom`: a morphism of filtered objects is an
  isomorphism if and only if its underlying morphism and all its level maps `F^iA ⟶ F^iB` are,
  equivalently if and only if its underlying morphism is an isomorphism and it is cartesian
  (`IsStrictHom`); in particular isomorphisms are cartesian (`isStrictHom_of_isIso`). Cartesian
  morphisms are stable under base change once the fibre product is computed both on the
  underlying objects and on every step (`isStrictHom_of_isPullback`, by pasting).
* Functoriality of the induced and quotient filtrations in a commutative square over a morphism
  `u : A' ⟶ A` of filtered objects: `FilteredObject.pullbackMap : pullbackObj A' m' ⟶ pullbackObj
  A m` (cartesian when `u` is, `isStrictHom_pullbackMap`; an isomorphism over isomorphisms,
  `pullbackMapIso`) and `FilteredObject.pushforwardMap : pushforwardObj A' e' ⟶ pushforwardObj A
  e`, and the inclusion
  `pullbackObjHom : pullbackObj A (k ≫ n) ⟶ pullbackObj A n` of `X ⊆ Y ⊆ A` with their induced
  filtrations, which is cartesian (`isStrictHom_pullbackObjHom`), as is `pullbackHom A m`
  (`isStrictHom_pullbackHom`). Cartesian morphisms cancel on the right (`isStrictHom_of_comp`).
  This is the vocabulary of Stacks 0129 (`StacksCore.CategoryTheory.Filtration.Subquotient`).
-/

@[expose] public section

namespace CategoryTheory

open Limits Opposite

variable {C : Type*} [Category* C] {I : Type*} [Category* I] {J : Type*} [Category* J]

namespace Filtration

variable {X : C}

/-- The transition map `F^iX ⟶ F^jX` followed by the inclusion `F^jX ⟶ X` is the inclusion
`F^iX ⟶ X`. -/
@[reassoc]
lemma diagram_map_comp_ι_app (F : Filtration X I) {i j : I} (f : i ⟶ j) :
    F.diagram.map f ≫ F.ι.app j = F.ι.app i := by
  simpa using F.ι.naturality f

/-- The transition maps of a filtration are monomorphisms. -/
instance (F : Filtration X I) {i j : I} (f : i ⟶ j) : Mono (F.diagram.map f) :=
  mono_of_mono_fac (F.diagram_map_comp_ι_app f)

/-- The step morphism `F^iX ⟶ F^jX` of a filtration along an index arrow `f : i ⟶ j`. This is
`F.diagram.map f`, wrapped in a definition so that `simp` does not unfold it through
`Functor.comp_map`; conversely `simp` folds `F.diagram.map f` back into `F.step f` through
`toMonoOver_map_hom_left`. -/
def step (F : Filtration X I) {i j : I} (f : i ⟶ j) : F.obj i ⟶ F.obj j :=
  F.diagram.map f

/-- The step `F^iX ⟶ F^jX` followed by the inclusion `F^jX ⟶ X` is the inclusion `F^iX ⟶ X`. -/
@[reassoc (attr := simp)]
lemma step_comp_ι_app (F : Filtration X I) {i j : I} (f : i ⟶ j) :
    F.step f ≫ F.ι.app j = F.ι.app i :=
  F.diagram_map_comp_ι_app f

/-- The step in the form `simp` produces after unfolding `diagram` (through `Functor.comp_map` and
`Over.forget_map`); folding it back lets the `step` lemmas fire. -/
@[simp] lemma toMonoOver_map_hom_left (F : Filtration X I) {i j : I} (f : i ⟶ j) :
    (F.toMonoOver.map f).hom.left = F.step f := rfl

section Pullback

variable [HasPullbacks C]

end Pullback

section Pushforward

variable [HasImages C]

end Pushforward

section Bot

variable [HasInitial C] [InitialMonoClass C]

end Bot

end Filtration

namespace FilteredObject

variable {A B : FilteredObject C I}

/-- The level maps of a morphism of filtered objects commute with the steps. -/
@[reassoc (attr := simp)]
lemma step_natTrans_app (φ : A ⟶ B) {i j : I} (f : i ⟶ j) :
    A.filtration.step f ≫ φ.natTrans.app j = φ.natTrans.app i ≫ B.filtration.step f :=
  φ.natTrans.naturality f

section PullbackObj

variable [HasPullbacks C]

end PullbackObj

section IsStrictHomPullback

variable {P M D A : FilteredObject C I}

end IsStrictHomPullback

section PushforwardObj

variable [HasImages C]

end PushforwardObj

section Bot

variable [HasInitial C] [InitialMonoClass C]

end Bot

section PullbackMap

variable [HasPullbacks C] {A' A : FilteredObject C I} (u : A' ⟶ A) {Y' Y : C} (m' : Y' ⟶ A'.X)
  (m : Y ⟶ A.X) (ψ : Y' ⟶ Y) (h : ψ ≫ m = m' ≫ u.hom)

end PullbackMap

section PullbackMapIso

variable [HasPullbacks C] {A' A : FilteredObject C I} (e : A' ≅ A) {Y' Y : C} (m' : Y' ⟶ A'.X)
  (m : Y ⟶ A.X) (ψ : Y' ≅ Y) (h : ψ.hom ≫ m = m' ≫ e.hom.hom)

end PullbackMapIso

section PullbackObjHom

variable [HasPullbacks C] (A : FilteredObject C I) {X Y : C} (k : X ⟶ Y) (n : Y ⟶ A.X)

end PullbackObjHom

section PushforwardMap

variable [HasImages C] [HasImageMaps C] {A' A : FilteredObject C I} (u : A' ⟶ A) {Z' Z : C}
  (e' : A'.X ⟶ Z') (e : A.X ⟶ Z) (φ : Z' ⟶ Z) (h : e' ≫ φ = u.hom ≫ e)

end PushforwardMap

end FilteredObject

end CategoryTheory
