# The tactic `exact_mod_proofs_lenient`

Module `Langlands.Tactic.ExactModProofsLenient`. It defines one tactic,
`exact_mod_proofs_lenient`, and the helper `rebuildLenient` in the namespace
`Langlands.Tactic.ExactModProofs`. It proves no mathematics. It imports
`Langlands.Tactic.ExactModProofs` and reuses its state, binder records and helper
functions (`State`, `Binder`, `neededBinders`, `bindAll`).

## What the tactic does

`exact_mod_proofs_lenient e` behaves like `exact_mod_proofs e` (see
`Langlands.Tactic.ExactModProofs`) with one change. The goal `G` and the type
`G'` of `e` are walked side by side. Where they differ at a pair of proofs `r`
(from `G`) and `q` (from `G'`), the pair becomes a parameter of an auxiliary
motive `M`. The goal is closed by `Eq.mp (Eq.refl (M r₁ … rₙ)) e`.

`exact_mod_proofs` gives each parameter a type rebuilt from the inferred
propositions of `r` and `q`, and it fails if these propositions differ other
than at proofs. `rebuildLenient` tries the same rebuilding. If it fails, it
restores the state and uses the inferred proposition of `r` as the type of the
parameter.

Typical differences that `exact_mod_proofs` rejects:

- one proposition mentions an abbreviation where the other mentions its value,
  such as `Ab` and `AddCommGrpCat`;
- the instance arguments of a proposition are written differently.

## Why the result is still checked

Lenience only moves a check to the kernel; it does not weaken it. The parameter
of `M` has the type of `r`, so the term `M q₁ … qₙ` type-checks only if the
inferred type of each `q` is definitionally equal to the type of `r`. The kernel
verifies this when it checks the final term. As with `exact_mod_proofs`, the
motive is added with `Lean.Meta.mkAuxDefinition` and `zetaDelta := true` without
a `MetaM` type check, and the kernel checks the motive and the final proof term.
For differences such as an abbreviation against its value, these kernel checks
are cheap. The rest of the goal is still compared syntactically.

## Use in the Library

`Langlands.Henniart.Laumon.specialStalkTransport_eq` (module
`Langlands.Correspondence.Laumon.SpecialStalkTransportLaws`) and
`Langlands.Henniart.Laumon.pointStalkAction_eq_specialStalkTransport` (module
`Langlands.Correspondence.Laumon.SpecialStalkIntertwining`) use it. They match
lemmas proved for arbitrary data with the bodies of the Library definitions
`specialStalkTransport` and `pointStalkAction`. Those bodies carry abstracted
proofs typed with `Ab`, while the lemmas carry inline proofs typed with
`AddCommGrpCat`.
