# The tactic `generalize_unchecked`

Module `Langlands.Tactic.GeneralizeUnchecked`. It defines one tactic, in the namespace
`Langlands.Tactic.GeneralizeUnchecked`, and proves no mathematics. It imports
`Lean.Elab.Tactic.ElabTerm` and `Lean.Meta.Transform` from Lean itself and nothing else.

## What the tactic does

`generalize_unchecked x := e` replaces the main goal `G[e]` by `∀ x, G[x]`. Here `G[x]` is `G`
with the matches of the term `e` replaced by the bound variable `x`. The tactic does not
introduce `x`. The old goal is closed by the application `m e` of the metavariable `m` of the
new goal.

The tactic replaces the matching expressions visited by `Lean.Meta.transform`. This traversal
descends to the head and the arguments of an application, skipping its intermediate application
prefixes: in `f a b` it visits `f`, `a` and `b`, but not `f a`. It also descends into the
domains and bodies of binders and `let`s, `let` values and projected structures, and it stops at
a match. A visited expression matches `e` if it is syntactically equal to `e`, or if it has the
head symbol and the number of arguments of `e` and is definitionally equal to `e` at instances
transparency. An occurrence of `e` in the goal that is only an intermediate application prefix,
such as `Nat.add x` in `Nat.add x y = Nat.add x y`, is therefore not replaced. The tactic fails
if no visited expression matches.

## How it differs from `generalize`

Lean's `generalize e = x` serves the same purpose, but it can exceed the heartbeat limit on
goals that are large expressions with much sharing, such as equations between morphisms built
from derived functors and comparison isomorphisms. The differences are these.

- `Lean.Meta.transform` caches its results by structural equality, so the tactic processes each
  structurally distinct visited expression once. `generalize` uses `Lean.Meta.kabstract`, which
  descends into both children of every application and so also finds occurrences that are
  application prefixes. It visits the goal as a tree without a cache, so its cost grows with the
  unshared size of the goal, which can be exponentially larger.
- The abstracted goal `∀ x, G[x]` is not type-checked by the elaborator. `generalize` checks the
  abstracted goal (`Lean.Meta.isTypeCorrect`), and on such goals the check can meet the same
  unfoldings of large terms as a direct conversion. The kernel checks the final proof term, so a
  generalization that is not type-correct makes the declaration fail in the kernel and cannot
  produce an unsound proof.
- The new goal keeps `x` bound. If it is closed by a term `p : ∀ x, G[x]`, given for instance as
  `exact id (fun x => …)`, the final proof term contains `id p e`. The kernel checks `p` with
  `x` a free variable, so the expensive term `e` stays opaque there. The application `id p e`
  has type `G[e]`, which is the old goal up to the matches found at instances transparency. The `id` is needed because `instantiateMVars` would β-reduce a bare
  `(fun x => q) e` and so substitute `e` back into `q`.

## Use

In the Library, the proof of `nearbyGenericFibreComparison_extendScalars` (module
`Langlands.Correspondence.Laumon.NearbyGenericFibreCoefficients`) uses the tactic to replace
twelve isomorphisms and comparison maps by variables before applying an abstract diagram chase.
