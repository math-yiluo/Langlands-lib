module

public import Mathlib.CategoryTheory.ConcreteCategory.ReflectsIso
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Stalks
public import StacksFrontier.Topology.Sheaves.AlgebraicStructure.Defs
public import StacksFrontier.Topology.Sheaves.ClosedImmersion.Pushforward

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Pushforward along the inclusion of a closed subset (Stacks 00AH)

Let `X` be a topological space, `Z ⊆ X` a closed subset and `i : Z → X` the
inclusion. Let `(C, F)` be a *type of algebraic structure* in the sense of
Stacks 007L: a category `C` together with a faithful functor `F : C ⥤ Type`
that preserves limits and filtered colimits and reflects isomorphisms. Assume
moreover that `(C, F)` has a *final object* `0`: a terminal object of `C` whose
image `F 0` is a singleton. Then the pushforward

  `i_* : Sh(Z, C) ⥤ Sh(X, C)`

is fully faithful, and a sheaf `G ∈ Sh(X, C)` lies in its essential image
exactly when `G_x ≅ 0` for every `x ∈ X \ Z`.

## The shared 007L vocabulary

`AlgebraicStructureType` and its companion `AlgebraicStructureType.WithFinal`
are the project's single encoding of Stacks 007L;
`StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitialAlgStruct.lean`
states the open-inclusion counterpart of this lemma over the same structure. The
bundle carries `F.ReflectsIsomorphisms`, which is 007L's requirement that a
morphism `a → b` be an isomorphism as soon as `F a → F b` is bijective.

## Modelling choices

* Sheaves valued in `C` on `X : TopCat` are `TopCat.Sheaf C X`, with underlying
  presheaf `(Opens X)ᵒᵖ ⥤ C`; the stalk of `G` at `y` is
  `TopCat.Presheaf.stalk G.obj y` and the pushforward along `f : Y ⟶ X` is
  `TopCat.Sheaf.pushforward C f`, acting by `(f_* G)(U) = G(f⁻¹ U)`.
* Stacks 007L asks only for filtered colimits in `C`, and that is all the main
  statements use: the stalk `G_x` is written as the filtered colimit
  `colimit ((OpenNhds.inclusion x).op ⋙ G.obj)`, which is the definition of Mathlib's
  `TopCat.Presheaf.stalk` without that API's `HasColimits C` requirement.
* The objects of `C` live in a universe `w` independent of the universe `u` of `X` (the
  homs of `C` live in `u`), so that `CommRingCat.{u}`, `Ab.{u}`, … on `X : TopCat.{u}`
  are covered. The older statements `full_and_faithful_pushforward_subsetInclusion` and
  `essImage_pushforward_subsetInclusion_iff` take `AlgebraicStructureType.{u, u}` with
  `HasColimits C`; such a `C` is small and complete, hence thin, so they only cover a
  degenerate case and are kept as corollaries.
* "Fully faithful" is the conjunction of `Functor.Full` and `Functor.Faithful`,
  and the essential image is `Functor.essImage`.
* Full faithfulness (`full_and_faithful_sheafPushforward_subsetInclusion`) needs no
  hypothesis on `Z` at all — it holds for an arbitrary subset, because the only
  input is that `Opens.map i` is surjective on opens and cover-dense. Closedness
  of `Z` is used only for the essential-image description, where it makes `Zᶜ`
  open and hence a neighbourhood of every point outside `Z`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat
universe u v w

/-- A type of algebraic structure `(C, F)` *has a final object `0`* if `C` has a
terminal object whose image under `F` is a singleton. No assumption is made that
`0` is initial.

Declared outside `namespace Stacks` on purpose: the name has to be
`AlgebraicStructureType.WithFinal` for dot notation `S.WithFinal` to resolve against
`S : AlgebraicStructureType`, and inside the namespace it would be
`Stacks.AlgebraicStructureType.WithFinal`. -/
structure AlgebraicStructureType.WithFinal (S : AlgebraicStructureType) where
  /-- The chosen terminal/final object of `C`. -/
  zero : S.C
  /-- Witness that `zero` is terminal in `C`. -/
  isTerminal : IsTerminal zero
  /-- Witness that `F.obj zero` is a singleton (has a unique element). -/
  fZeroUnique : Unique (S.F.obj zero)

namespace Stacks

/-! ### Cover-density of the inclusion on opens -/

end Stacks
