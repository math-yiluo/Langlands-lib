# The tactic `exact_mod_proofs`

Module `Langlands.Tactic.ExactModProofs`. It defines one tactic and its helper functions, in the
namespace `Langlands.Tactic.ExactModProofs`, and proves no mathematics. It imports
`Lean.Elab.Tactic.ElabTerm` and `Lean.Meta.Closure` from Lean itself and nothing else.

## What the tactic does

`exact_mod_proofs e` closes the main goal `G` with a term `e : G'` when a structural
comparison of `G` and `G'` succeeds. The comparison requires two things:

- `G` and `G'` are the same expression except at subterms that are proofs;
- for each pair of proofs at which they differ, the propositions that Lean infers for the two
  proofs pass the same comparison in turn: they are the same expression except at proofs, whose
  inferred propositions are compared again, and so on.

Since Lean identifies any two proofs of a proposition, such a `G'` is definitionally equal to
`G`, and `exact e` is correct in principle. The tactic exists for the cases in which `exact e`
exceeds the heartbeat limit, in elaboration or in the kernel. It builds a proof term whose
kernel check compares only the proofs that differ.

The comparison is syntactic: it unfolds no definition and reduces nothing. The condition is
therefore narrower than "`G` and `G'` are definitionally equal and differ only at proofs", and
the tactic can fail where `exact e` succeeds. For example, let `def Alias : Prop := True`,
`F : True → Prop`, `p : True` and `q : Alias`. The propositions `F p` and `F q` differ only at
the proof argument, and `exact` passes from one to the other. `exact_mod_proofs` does not: the
inferred propositions of `p` and `q` are the distinct constants `True` and `Alias`, which the
comparison does not unfold. With `r : True` in place of `q` it succeeds.

## When the two types differ only in proofs

When Lean elaborates a definition, it replaces the proofs nested in the body by auxiliary
theorems named `_proof_1`, `_proof_2`, … after the definition. A proposition defined by
`def S : Prop := …` therefore unfolds to an expression in which, for instance, a `CommSq`
argument or an instance of a `Prop`-valued class is an application of `S._proof_k`. A theorem
stated in the same words elsewhere is elaborated afresh and keeps the proofs as they were
written. The type of the theorem and the corresponding part of `S` are then equal except at
these proofs.

The kernel decides `G' ≡ G` by a recursive comparison that does not always reach the proofs. For
an application whose head is a projection of a structure, such as `CategoryStruct.comp`,
`Functor.map`, `Functor.obj` or `NatTrans.app`, with structure arguments that are not
syntactically equal, it reduces both sides before it compares the arguments. When the structure
arguments are large concrete terms (derived functors, comparison isomorphisms of derived
categories), this reduction can cost far more than the heartbeat limit allows, although only
proofs differ.

## The proof term

The tactic walks `G` and `G'` side by side (`rebuild`). Where the two subterms are equal it
keeps them. Where they differ and are proofs, it records a **hole**: the pair of proofs `r` from
`G` and `q` from `G'`. Where they differ and are not proofs, it descends into applications,
`λ`, `∀` and projections; any other difference between subterms that are not proofs is an
error. Metadata annotations at the head of a subterm are ignored. The walk does not descend
into `let` expressions: two that differ are reported as an error.

Let the holes be `(r₁, q₁), …, (rₙ, qₙ)`. The tactic adds to the environment an auxiliary
definition `M`, the **motive**, which is `G` with the `i`-th hole replaced by the `i`-th
parameter of `M`, closed over the local context. So `M r₁ … rₙ` unfolds to `G` and
`M q₁ … qₙ` unfolds to `G'`. The goal is closed with

    Eq.mp (Eq.refl (M r₁ … rₙ)) e

where `Eq.mp` is applied at the propositions `M q₁ … qₙ` and `G`, so that `Eq.refl (M r₁ … rₙ)`
is checked against `M q₁ … qₙ = G` and `e` against `M q₁ … qₙ`.

The kernel then has three comparisons to make:

- `M r₁ … rₙ ≡ M q₁ … qₙ`. Both sides are applications of the same constant `M`, which is an
  ordinary definition, so the kernel compares the arguments first. They are proofs, and the
  kernel accepts two proofs once their types agree.
- `M r₁ … rₙ ≡ G` and `M q₁ … qₙ ≡ G'`. The kernel unfolds `M`; after substitution the two
  sides are syntactically equal, except for the β-redexes described below.

## Details of the construction

**Holes under binders.** A proof found under `λ` or `∀` binders may contain the bound
variables. The hole is then abstracted over the binders crossed on the way on which the two
proofs depend, directly or through the types of later such binders (`neededBinders`), and the
motive applies its parameter to those variables. After `M` is unfolded this leaves a β-redex
`(fun x => r) x` at the place of the proof. Such a redex is at a proof position, but it makes
the terms above it differ syntactically, and a projection application above it may be reduced
again. Abstracting only over the binders that the proofs need keeps redexes to the proofs that
do depend on a bound variable; a proof that depends on none is substituted as it stands.

**Types of holes.** The tactic recursively compares the inferred propositions of a differing
pair of proofs `rᵢ`, `qᵢ`. If they are syntactically equal, that proposition is the type of the
`i`-th parameter of `M`. If they differ only at proofs, in the sense of the same walk, the type
of the parameter is rebuilt by the walk and may mention earlier parameters, so that it
specializes to the type of `rᵢ` at `r₁, …, rᵢ₋₁` and to the type of `qᵢ` at `q₁, …, qᵢ₋₁`. If
the comparison reaches subterms that differ and are not proofs, for instance distinct constant
heads, the tactic fails, even when the two inferred propositions are definitionally equal. For
a hole under binders, three types of each binder are tracked: its type in
`G`, its type in `G'`, and its rebuilt type (`Binder`).

**Sharing.** Holes are indexed by the pair of abstracted proofs, so a pair that occurs several
times gives one parameter, and the results of the walk are cached by the pair of subterms and
the binders crossed.

**Closure of the motive.** `M` is added with `Lean.Meta.mkAuxDefinition` and
`zetaDelta := true`. With this option the closure over the local context replaces local
definitions by their values, and `mkAuxDefinition` does not type-check the body in `MetaM`
before it adds the definition. That check would meet the same expensive unfoldings as a direct
`exact e`. The kernel checks `M` when it is added, and it checks the final proof term, so
nothing is assumed about the correctness of the walk.

**Universe.** `Eq.mp` and `Eq.refl` are instantiated at the universe level of `G`, obtained by
`getLevel`, so the tactic also applies to goals that are not propositions.

## Failure

- If the elaborated term has unassigned metavariables, the tactic fails. The term is elaborated
  without the goal as expected type, so it must be determined by its own arguments.
- If two subterms that are not proofs differ in a way other than through their own subterms
  (different constants, a different shape, different projection indices), the tactic fails and
  prints the two subterms. This applies to the subterms of `G` and `G'` and to the subterms of
  the inferred propositions of every differing pair of proofs. The tactic makes no attempt to
  unfold definitions or to reduce: a definition and its unfolding, or an alias and the
  proposition it abbreviates, count as different, although `exact` would accept them.
- If `G` and `G'` are syntactically equal, the goal is closed with `e` directly.

## Use in the Library

`Langlands.Henniart.Laumon.nearbySpecializationNaturality` (module
`Langlands.Correspondence.Laumon.NearbySpecializationProof`) uses it three times, to pass from
theorems stated on their own to clauses of the proposition
`Langlands.Henniart.Laumon.NearbySpecializationNaturalityStatement`.
