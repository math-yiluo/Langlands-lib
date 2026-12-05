# The tactic `exact_opaque`

Module `Langlands.Tactic.ExactOpaque`. It defines one tactic in the namespace
`Langlands.Tactic` and proves no mathematics. It imports
`Langlands.Tactic.AbstractDefinitionalEquality` and `Lean.Elab.Tactic.ElabTerm`.

`exact_opaque [c₁, …, cₙ] e` closes the main goal with a proof `e` of a
definitionally equal proposition:

1. It resolves the identifiers `cᵢ` to global constants.
2. It elaborates `e` without expected type.
3. It assigns to the goal the term built by `Langlands.Tactic.castWithOpaque`
   (module `Langlands.Tactic.AbstractDefinitionalEquality`).

That function inlines `let`s and checks the conversion from the type of `e` to
the goal in an auxiliary theorem where the constants `cᵢ` are abstracted as
parameters. So the kernel compares the two propositions without unfolding the
`cᵢ`. If they are not definitionally equal with the `cᵢ` treated as opaque, the
kernel rejects the auxiliary theorem. Nothing is assumed.

## When it helps

Suppose two propositions differ only in subterms that are cheap to compare,
for instance implicit objects written through abbreviations. Suppose also that a
heavy constant occurs in both under structure projections such as
`NatTrans.app`, `Iso.hom` or `Functor.map`. The kernel unfolds projection
applications before it compares their arguments. If the constant is, for
example, a composition isomorphism cast by `Eq.rec` along a nontrivial equation
of morphisms, unfolding it makes the kernel attempt an expensive and failing
definitional check of that equation. With the constant kept opaque, the
comparison reaches the cheap differences directly.

## Use in the Library

- `Langlands.Correspondence.Laumon.ChartModelGaloisIntertwining` and
  `Langlands.Correspondence.Laumon.TraitEndStalkTransport` use it with
  `leftDerivedUpperStarCompOfEq` kept opaque.
- `Langlands.Correspondence.Laumon.TraitEndChartTransport` uses it with
  `leftDerivedUpperStarCompOfEq` together with `specialStalkTransport`, and in
  some uses also `pointStalkAction`, kept opaque.
