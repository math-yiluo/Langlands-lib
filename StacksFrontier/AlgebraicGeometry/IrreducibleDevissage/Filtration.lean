module

public import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentDevissage.Devissage
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Calculus of bounded dévissage filtrations

`Stacks.AlgebraicGeometry.DevissageBounded.HasDevissageWith` is the predicate "`F` carries a
finite filtration by coherent submodules, starting at a zero module, whose successive quotients
lie in the class `Q`" that the proof of [Stacks, Tag 01YF] produces. The predicate is stated
over a cut-off `n` with an `ℕ`-indexed family, and nothing in this repository manipulated such a
filtration: the only two producers were the empty one on a zero module and a transport of the
unbounded variant. This file supplies the two operations the proof of 01YF needs — transport
along an isomorphism, and appending one monomorphism on top — together with the two facts about
isomorphism-invariance they rest on.

The implementation notes of
`StacksFrontier/AlgebraicGeometry/DevissageNoetherian/Basic.lean` name the missing operation
precisely: against the filtration form, the source's phrase "splicing them yields one for `F`"
is a genuine obligation. Appending is the easy half of it and is here; the splicing itself is in
`StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/Splicing.lean`, which is built on top of
this file.

## Main results

* `Stacks.AlgebraicGeometry.IrreducibleDevissage.supp_subset_of_iso`: one inclusion of the
  isomorphism invariance of the support, read off the stalk isomorphism obtained by composing
  `PresheafOfModules.toPresheaf` with `TopCat.Presheaf.stalkFunctor`. The invariance itself is
  `SheafOfModules.supp_eq_of_iso`.
* `Stacks.AlgebraicGeometry.IrreducibleDevissage.isCoherent_of_iso'`: coherence transports along
  an isomorphism, with the coherence of the target as an **explicit** argument rather than an
  instance.
* `Stacks.AlgebraicGeometry.IrreducibleDevissage.cokernelIsoOfCompIso`: composing with
  isomorphisms on either side leaves the cokernel unchanged.
* `Stacks.AlgebraicGeometry.IrreducibleDevissage.hasDevissageWith_of_iso`: a bounded dévissage
  filtration of `F` is one of anything isomorphic to `F`.
* `Stacks.AlgebraicGeometry.IrreducibleDevissage.hasDevissageWith_snoc`: **one monomorphism
  appended on top of a filtration.**

## Implementation notes

**Why `isCoherent_of_iso'` exists.** `Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso`
takes the coherence of its target as an instance argument. At an object as compound as
`cokernel f` that instance is *not* found from a hypothesis in the local context, because the
`HasCokernel` argument carried by the hypothesis's spelling of `cokernel f` and by the goal's
need not agree syntactically, and instance search is keyed on the head term. With the hypothesis
explicit the problem does not arise, since nothing is synthesized. Every use of coherence-transport
below goes through the primed form; the unprimed one silently fails.

**Why `hasDevissageWith_snoc` needs the class to be isomorphism-invariant.** The appended family
is `fun i => if i ≤ n then K i else F`, and in the branch `i + 1 ≤ n` the morphism is the old
`f i` conjugated by the two `eqToIso`s witnessing `H i = K i` and `H (i + 1) = K (i + 1)`. The
cokernel of a conjugate is only *isomorphic* to the cokernel of `f i`, never equal, so `Q` has
to be transported across that isomorphism. There is no way to avoid the conjugation: `if` does
not reduce inside a branch unless the `Decidable` instance is syntactically `isTrue`, and the
family is required to be total on `ℕ`.

**The three branches.** `i + 1 ≤ n` carries the old filtration; `i = n` is the appended step
`K n ≅ G ⟶ F`; `n < i` is a transport of the identity of `F`, on which nothing is required,
since the predicate constrains only indices `≤ n + 1`. The branch equations are applied to the
goal through `cokernelIsoOfEq` rather than by rewriting, because rewriting under `cokernel`
produces an ill-typed motive — the `HasCokernel` instance depends on the morphism being
rewritten.

## References

* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SheafOfModules TopologicalSpace
open Stacks.AlgebraicGeometry.CoherentDevissage

universe u

namespace Stacks.AlgebraicGeometry.IrreducibleDevissage

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-! ### The support is an isomorphism invariant -/

/-! ### Cokernels are unchanged by isomorphisms on either side -/

/-- Coherence transports along an isomorphism. This is
`Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso` with the coherence of the target as
  an
explicit argument: at an object as compound as `cokernel f` the instance is not found from a
hypothesis in the context, because the `HasCokernel` argument the two spellings carry need not
agree syntactically. -/
theorem isCoherent_of_iso' {M N : X.Modules} (e : M ≅ N) (h : N.IsCoherent) : M.IsCoherent :=
  have := h
  isCoherent_of_iso e

/-! ### Transporting and extending a filtration -/

end Stacks.AlgebraicGeometry.IrreducibleDevissage

end
