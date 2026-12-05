# Applications and conversions left to the kernel

Module `Langlands.Tactic.KernelApplication`. It defines elaboration helpers in the namespace
`Langlands.Tactic.KernelApplication` and proves no mathematics. It imports
`Lean.Elab.Tactic.ElabTerm`, `Langlands.Tactic.AbstractDefinitionalEquality` and
`Langlands.Tactic.ExactModProofsReducible`; it reuses the structures `Binder`, `Hole` and
`ReducibleState` and the functions `bindAll` and `neededBinders` of the namespace
`Langlands.Tactic.ExactModProofs` (pages `Langlands/Tactic/ExactModProofs.md` and
`Langlands/Tactic/ExactModProofsReducible.md`), and `castWithOpaque` of
`Langlands.Tactic.AbstractDefinitionalEquality`.

The helpers serve statements about large categorical terms, such as composites of derived
functors, where a unification by the elaborator is too slow. Each of them either only builds a
term, or produces a proof that the kernel checks; nothing is assumed.

## Term and hypothesis helpers

- `dom_hom% F, A, B, e` elaborates the morphism `e : A ⟶ B` in the domain category of the
  functor `F`, with the category instance read from the type of `F`. This fixes the instance of
  the morphism type to the one `F.map` expects.
- `note_dom h := f`, for a local hypothesis `f : A → B`, adds the hypothesis `h : B` with value
  `f ?x` and puts the new goal `?x : A` first. `A` is taken from the type of `f` as it stands, so
  the new goal can be closed by a tactic that compares `A` syntactically with the type of a
  proof.
- `exact_conv h` closes the goal with the hypothesis `h` whose type is definitionally equal to
  the goal: the proof is `castWithOpaque #[] h goal`, an auxiliary theorem `T → G` over the free
  variables, checked by the kernel.
- `note_term h := t` elaborates `t` without expected type and adds the hypothesis `h` with the
  inferred type of `t`, as it stands.

## Conversion modulo proofs

`exact_mod_proofs_defeq [n] e` closes the goal `G` with `e : G'` when `G` and `G'` differ only at
proofs, as for `exact_mod_proofs_reducible`, with two relaxations in the walk
`rebuildDefEq`:

- a pair of subterms with different head constants is first compared after unfolding one head
  to the other (`unfoldTo`: weak head normalization without delta, then at most 16 unfoldings
  of the head with all transparency, each with a budget of 20000 heartbeats, `boundedMeta`);
- inside the inferred propositions of two differing proofs, a pair of subterms on which the
  structural comparison fails is accepted if the two are definitionally equal with all
  transparency within a budget of 20000 heartbeats.

Other differences are reported as errors. As in `exact_mod_proofs`, the differing proofs become
the arguments of an auxiliary definition (the motive), and the proof of `G` is `Eq.mp` of the
reflexivity between the motive applied to the proofs of `G` and to those of `G'`
(`convertModProofsFun`, `convertModProofs`). The kernel checks that reflexivity, which holds by
proof irrelevance and the definitional equalities found by the walk. With the numeral `n`, the
implication `G' → G` is added as an auxiliary theorem checked by the kernel with
`maxHeartbeats n`.

## Common representatives of proofs

`canon_all [n] h₁ … hₖ` replaces the goal and the hypotheses `hᵢ` by statements in which each
visited proof subterm with no loose bound variables is replaced by a representative: the first
such proof visited, starting with the goal, whose proposition has the same *skeleton*
(`canonProofs`). The traversal does not descend into a proof it has handled; it leaves bare
local and bound variables (and metavariables, sorts and literals) in place, and it does not
replace a proof with loose bound variables, though it descends into it. The skeleton of a proposition
(`skeleton`) unfolds alias constants (`aliasValue?`: reducible constants, not projections or
instances, whose value is a constant applied to variables, constants or sorts, such as `Ab`),
normalizes universe levels and replaces every instance-implicit argument of a constant by a
placeholder. The new statements are connected to the old ones by `convertModProofs`, so a
representative whose proposition is not in fact interchangeable with the original makes the
conversion fail rather than prove anything false. With the numeral `n`, the conversions are
auxiliary theorems checked by the kernel with `maxHeartbeats n`.

## Use in the Library

- `Langlands.Correspondence.Laumon.FourierFiniteCyclesStalkEquivariance` uses `dom_hom%`,
  `note_dom`, `exact_mod_proofs_defeq` and `exact_conv`.
- `Langlands.Correspondence.Laumon.FourierFiniteCyclesEquivariance` uses `canon_all`,
  `note_term` and `exact_mod_proofs_defeq`.
- `Langlands.Correspondence.Laumon.FourierFiniteCyclesNaturality` uses `dom_hom%`, `note_dom`
  and `exact_conv`.
- `Langlands.Correspondence.Laumon.FourierFiniteCyclesReduction` uses `exact_mod_proofs_defeq`.
