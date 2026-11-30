# The tactic `rewrite_syntactic`

Module `Langlands.Tactic.RewriteSyntactic`. It defines one tactic and its helper function
`rewriteSyntacticAt`, in the namespace `Langlands.Tactic.RewriteSyntactic`, and proves no
mathematics. It imports `Lean.Elab.Tactic.ElabTerm` from Lean itself and nothing else.

## What the tactic does

`rewrite_syntactic e at h`, for a proof `e : t = s` and a hypothesis `h : T`, replaces `h` by a
hypothesis of the same name whose type is `T[t := s]`: every subterm of `T` that is
syntactically equal to `t` (equal as an expression, after instantiating metavariables) is
replaced by `s`. The new hypothesis is proved by

    Eq.ndrec (motive := fun x ↦ T[t := x]) h e

and the old one is cleared if nothing else depends on it.

It differs from `rw [e] at h` in two ways:

- **Matching.** `rw` finds the occurrences of `t` with `kabstract`, which also accepts subterms
  that are definitionally equal to `t` at instance transparency. `rewrite_syntactic` replaces
  only exact syntactic copies of `t`.
- **No motive check.** `rw` checks in `MetaM` that the motive `fun x ↦ T[t := x]` is
  type-correct before it builds the proof term. `rewrite_syntactic` does not; the kernel checks
  the motive and the proof term when the declaration that uses the tactic is added.

## Why the kernel check is cheap

To check the application of `Eq.ndrec`, the kernel infers the type of `h`, which is `T`, and
compares it with the motive applied to `t`. That application β-reduces to `T` itself, because
replacing the abstracted occurrences by `t` gives back exactly the original expression. The
comparison is therefore between syntactically equal terms. The kernel also type-checks the
motive, which costs about as much as type-checking `T`.

## When to use it

The tactic is meant for a hypothesis whose type is large and contains an expensive term `t`,
such as a natural transformation between derived functors that is defined by a long composite.
The equation `e` then names `t` by a free variable `s`, typically obtained by
`obtain ⟨s, e⟩ : ∃ s, t = s := ⟨_, rfl⟩`. When Lean later compares the new type with another
expression, for instance in `exact h`, it compares an application such as `s.app X` with its
counterpart argument by argument, because `s` cannot be unfolded. With `t` in its place both
the elaborator and the kernel may unfold `t` when the arguments are not syntactically equal,
for instance when they contain definitionally equal but distinct instance terms.

`rw [e] at h` serves the same purpose in principle, but its motive check and its matching up to
instances compare subterms of `T` with `t` by definitional unfolding, which in such cases can
exceed the heartbeat limit.

## Failure

- If `e` is not a proof of an equation (after `whnfR` of its type), the tactic fails.
- If the type of `h` has no subterm syntactically equal to `t`, the tactic fails. In
  particular, an occurrence that differs from `t` only in instance arguments or by unfolding is
  not replaced.
- If the occurrences of `t` cannot be abstracted independently, for instance because the type
  of another subterm of `T` mentions `t` only up to definitional unfolding, the motive is
  ill-typed. The tactic itself succeeds, but the kernel rejects the proof term when the
  declaration is added.

## Use in the Library

`Langlands.Henniart.Laumon.extendScalarsComparison_pullbackExchange_core` (a private theorem of
the module `Langlands.Correspondence.Laumon.NearbyCycleCoefficientsProof`) uses it twice. There
it replaces the pullback exchanges `(traitNearbyModelGalois f σ hσ).pullbackExchange Λ` and
`(traitNearbyModelGalois f σ hσ).pullbackExchange Λ'` by free variables in the type of the
weil-conjectures theorem `NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app`.
