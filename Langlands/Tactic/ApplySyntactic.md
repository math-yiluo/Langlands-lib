# Applying a lemma by structural matching of its conclusion

This module defines two tactics, `apply_syntactic` and `apply_syntactic_congr`.
They state and prove no mathematics. They apply a lemma to a goal whose
categories and objects are large terms built from derived functors. In such
goals the same category or object often occurs in several presentations that
are definitionally equal but not syntactically equal. Examples are two
instance terms for the same structure, or an object written once through an
abbreviation and once unfolded. Ordinary `apply` or `exact` unifies the
conclusion with the goal. Unification compares every later occurrence of an
assigned metavariable, and the types of the assignments, with the value
assigned first. Each such comparison may unfold the derived functors far, and
the elaborator repeats comparisons that the kernel performs only once on the
finished proof term.

## `apply_syntactic e`

The tactic applies `e` to new metavariables, one for each leading `∀` of its
type. It then matches the conclusion against the goal by a structural walk
(`matchSyntactic`):

- equal subterms are accepted;
- an unassigned metavariable is assigned the corresponding subterm of the
  goal, without a comparison of types;
- two applications with the same head constant or head local variable and
  the same number of arguments are matched argument by argument, from the last
  argument to the first, and so are two projections with the same structure
  and index;
- any other pair is *closed* if its conclusion side has no unassigned
  metavariable, and is then accepted without comparison. Otherwise it is
  *open* and postponed. A postponed pair is walked again once its
  metavariables are assigned, or else compared by `isDefEq`.

Metavariables that occur only in the types of other metavariables are found
by walking the type of each assignment against the inferred type of its value
(`matchTypes`). The remaining metavariables become the new goals, in the
order of the binders of `e`.

The tactic does not check the closed pairs or the types of the assignments.
The kernel checks the complete proof term when the declaration is added, so a
pair that is not definitionally equal makes the declaration fail. The error
then appears at the declaration instead of at the tactic.

## `apply_syntactic_congr e`

This variant matches like `apply_syntactic`. It then closes the goal `G` with
`Eq.mp h (e' ?x₁ … ?xₙ)`.

- `e'` is `e` with each proof argument cast to the type of its binder by
  `castProofArgs`, whenever the two types are not syntactically equal.
- `h : C = G` is built by `congrProof` along the common structure of the
  instantiated conclusion `C` and the goal `G`, from the `hcongr` theorems of
  the head functions.

Where the two sides differ, `congrProof` uses a reflexivity proof. It first
compares the pair by `leafDefEq`, which is `isDefEq` within the heartbeat
budget `leafHeartbeats`. If that comparison fails, the reflexivity proof is
moved to an enclosing pair. The kernel then compares only the subterms at
which `C` and `G` differ, never the large terms that contain them.

Both tactics produce ordinary proof terms checked by the kernel. They
introduce no axioms and skip no kernel check.
