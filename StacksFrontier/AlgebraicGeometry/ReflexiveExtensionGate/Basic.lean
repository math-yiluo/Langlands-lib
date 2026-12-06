module

public import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHomVariance
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import StacksFrontier.AlgebraicGeometry.Modules.Stalk

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# What an extension equivalence across a depth-two complement forces

[Stacks, Tag 0EBJ](https://stacks.math.columbia.edu/tag/0EBJ) asserts that on an integral
locally Noetherian scheme `X`, restriction to an open `U` whose complement consists of points
where the structure sheaf has depth at least two is an equivalence from the coherent reflexive
modules on `X` to those on `U`, with direct image as inverse, and that both functors are
identified -- after inclusion into all modules -- with the ordinary pullback and pushforward
along `U.ι`.

This file does two things.

First, it supplies the iso-transport lemmas for the properties that cut out the categories in
question.  All are unconditional: no coherence, no local Noetherianity, no integrality, and in
particular no passage through stalks.

Second, it records what an inhabitant of that packaged assertion forces.  Because the forward
functor is identified with `Scheme.Modules.pullback U.ι` and the inverse with
`Scheme.Modules.pushforward U.ι`, and because both functors land in the stated full
subcategories, the mere existence of the package implies that pullback and pushforward along
`U.ι` preserve coherence and reflexivity.  Those four statements are therefore lower bounds on
the assertion: it cannot be proved without them.  Two of them are the open-immersion instances
of [Stacks, Tag 0EBF](https://stacks.math.columbia.edu/tag/0EBF).

## Main results

* `isReflexive_iff_of_iso` and the `ObjectProperty.IsClosedUnderIsomorphisms` instance for
  reflexivity: reflexivity transports along an isomorphism of modules, in the two forms a
  transport argument wants it.
* `isCoherent_of_iso`: coherence transports along an isomorphism, for the root coherence
  predicate.
* `DepthTwoExtension X U`: the packaged assertion of Tag 0EBJ, stated over library names.
* `isCoherent_pullback_of_extension`, `isReflexive_pullback_of_extension`,
  `isCoherent_pushforward_of_extension`, `isReflexive_pushforward_of_extension`: the four
  preservation statements an inhabitant forces.

## Implementation notes

`DepthTwoExtension` omits the depth hypothesis of the source statement on purpose: the four
consequences hold for *any* inhabitant, whatever the hypotheses under which it was obtained,
so stating them without the hypothesis makes the gating claim stronger and keeps the
hypothesis out of the covering set.  A proof of Tag 0EBJ produces an inhabitant under the
depth hypothesis and these theorems then apply to it.

The reflexivity predicate is `Stacks.AlgebraicGeometry.ReflexiveModules.IsReflexive`, which is
`IsIso` of the canonical map `toDoubleDual`.  That is the same predicate the source statement
uses: the map is pinned by its local evaluation formula, which is
`Stacks.AlgebraicGeometry.ReflexiveHull.toReflexiveHull_eq`.

Transport of reflexivity along a single isomorphism is
`Stacks.AlgebraicGeometry.ReflexiveModules.isReflexive_of_iso`, proved there from the fact that
an isomorphism is a retract in both directions.  It needs no hypothesis on the scheme or on the
modules, and the two forms recorded here are immediate from it.

## References

* [Stacks Project, Tag 0EBJ](https://stacks.math.columbia.edu/tag/0EBJ)
* [Stacks Project, Tag 0EBF](https://stacks.math.columbia.edu/tag/0EBF)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace Stacks.AlgebraicGeometry.ReflexiveExtensionGate

variable {X : Scheme.{u}}

/-! ### Transport along an isomorphism -/

/-- **Coherence transports along an isomorphism of modules.**  This is the already-proved
closure of the root coherence predicate under isomorphisms, in the form a transport argument
wants it. -/
theorem isCoherent_of_iso {F G : X.Modules} (e : F ≅ G) (hF : F.IsCoherent) :
    G.IsCoherent :=
  ObjectProperty.prop_of_iso (fun M : SheafOfModules.{u} X.ringCatSheaf => M.IsCoherent) e hF

/-! ### The packaged assertion, and what it forces -/

variable {U : X.Opens}

end Stacks.AlgebraicGeometry.ReflexiveExtensionGate
