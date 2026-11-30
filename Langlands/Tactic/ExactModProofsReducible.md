# The tactic `exact_mod_proofs_reducible`

Module `Langlands.Tactic.ExactModProofsReducible`. It defines one tactic and two helpers, in the
namespace `Langlands.Tactic.ExactModProofs`, and proves no mathematics. It imports
`Langlands.Tactic.ExactModProofs` and reuses its structures `Binder` and `Hole` and its
functions `bindAll` and `neededBinders`; the page `Langlands/Tactic/ExactModProofs.md` describes
those and the construction of the proof term, which this tactic shares.

## What the tactic does

`exact_mod_proofs_reducible e` closes the main goal `G` with a term `e : G'` under the conditions
of `exact_mod_proofs e`, relaxed at one place:

- `G` and `G'` are the same expression except at subterms that are proofs, exactly as for
  `exact_mod_proofs`;
- for each pair of proofs at which they differ, the propositions that Lean infers for the two
  proofs are compared by the same walk, and here, where that walk meets two subterms that are not
  proofs and differ structurally (distinct constants, a different shape, different projection
  indices), it accepts them if they are definitionally equal with reducible transparency
  (`withReducible isDefEq`). The relaxation holds throughout the inferred propositions, also
  inside the propositions of proofs nested in them.

The typical such pair is `Ab` and `AddCommGrpCat`: `Ab` is an abbreviation of `AddCommGrpCat`.
When an instance argument that is a proof is synthesized once in a context that writes the
category of abelian groups as `Ab` and once in a context that writes it as `AddCommGrpCat`, the
two proofs are interchangeable, but their inferred propositions differ at these two constants,
and `exact_mod_proofs` refuses them. A direct `exact e` may then exceed the heartbeat limit in
the same way as in the situations described on the page of `exact_mod_proofs`.

Subterms of `G` and `G'` themselves that are not proofs must still agree as written: the
relaxation applies only inside the inferred propositions of differing proofs.

## The construction

The walk `rebuildReducible a b bs inProp` is the walk `rebuild` of `exact_mod_proofs` with one
more argument, the flag `inProp`, which is false at the start and is set when the walk passes to
the inferred propositions of a differing pair of proofs. Its state `ReducibleState` holds the
holes, their index by the pair of abstracted proofs, and a cache of rebuilt subterms keyed by the
pair of subterms, the binders crossed and the flag.

When `inProp` is set and the structural comparison of two subterms that are not proofs fails,
the walk restores the state it had before that comparison (dropping holes recorded inside it),
checks `withReducible (isDefEq a b)` and, if it holds, keeps the subterm `a` of the goal's side.
Under a binder crossed inside a proposition the local variable takes the goal's binder type, as
in `exact_mod_proofs`. The rebuilt type of a hole therefore follows the goal's proposition at
such places. Otherwise the motive `M`, its closure over the local context and the final term
`Eq.mp (Eq.refl (M r₁ … rₙ)) e` are built as in `exact_mod_proofs`.

## What the kernel checks

As for `exact_mod_proofs`, the kernel checks `M` when it is added and the final term, so the
correctness of the walk is not assumed. The new comparisons are those between the type of a
proof `qᵢ` taken from `e` and the type of the `i`-th parameter of `M`, built from the goal's
side: where the walk kept a goal-side subterm in place of a reducibly equal one, the kernel
unfolds the reducible definitions involved, which for abbreviations such as `Ab` is immediate.

## Failure

- If the elaborated term has unassigned metavariables, the tactic fails.
- If two subterms of `G` and `G'` that are not proofs differ other than through their own
  subterms, the tactic fails and prints them.
- If two subterms of the inferred propositions of differing proofs differ structurally and are
  not definitionally equal with reducible transparency, the tactic fails with the error of the
  structural comparison.
- If `G` and `G'` are syntactically equal, the goal is closed with `e` directly.

## Use in the Library

`Langlands.Henniart.Laumon.vanishingCyclesFiniteProperExchange` (module
`Langlands.Correspondence.Laumon.VanishingCyclesFiniteProperExchangeProof`) uses it to pass from
the equations of `Langlands.Henniart.Laumon.exists_vanishingCyclesProperExchange` to clauses of
`Langlands.Henniart.Laumon.VanishingCyclesFiniteProperExchangeStatement`, where the proofs of
instance arguments are typed once with `Ab` and once with `AddCommGrpCat`.
