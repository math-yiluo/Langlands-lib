# The tactic `exact_opaque_unfolding`

Module `Langlands.Tactic.OpaqueElaboration`. It defines one tactic and its helper functions in
the namespace `Langlands.Tactic.OpaqueElaboration` and proves no mathematics. It imports
`Lean.Elab.Tactic.ElabTerm`, `Lean.Meta.Closure`, `Lean.Meta.Tactic.Delta`,
`Lean.Meta.Transform` and `Lean.Util.ForEachExprWhere`.

## What the tactic does

`exact_opaque_unfolding [a₁, …, aₘ] [c₁, …, cₙ] e` closes the main goal with the term `e`,
elaborated in a context where the constants `cᵢ` are free variables:

1. The definitions `aⱼ` (the *aliases*) are unfolded, by `deltaExpand`, in the goal and in the
   types of the local hypotheses; `let` expressions, local definitions and metadata are replaced
   by their contents (`inlineLets`, `expand`).
2. The constants to be made into variables are selected (`selectConstants`): the occurrences of
   the `cᵢ`, and repeatedly every constant occurrence whose type, with the aliases unfolded,
   mentions a selected occurrence. They are sorted so that each comes after the selected
   constants in its type.
3. A free variable is introduced for each selected constant and for each local hypothesis, with
   its type rewritten through the earlier replacements (`withReplacements`).
4. `e` is elaborated against the rewritten goal. The elaborator therefore cannot unfold any of
   the selected constants.
5. The proof is closed over the new variables into an auxiliary theorem (`mkAuxTheorem`), which
   the kernel checks, and the goal is assigned this theorem applied to the original constants
   and hypotheses.

The names in both lists are resolved as global constants; a name that does not resolve, such as
a private declaration of another module, is matched by its name without the private prefix
(`resolveName`, `matchesName`).

Nothing is assumed: the auxiliary theorem is checked by the kernel, and its application to the
original constants is type-correct because the aliases unfold by definition.

## When it helps

For statements about composites of derived functors, a direct `exact` can make the elaborator or
the kernel unfold `CategoryTheory.Functor.leftDerivedFunctor` and
`CategoryTheory.Functor.rightDerivedFunctor` while comparing a composite functor applied to an
object with an iterated application. With these constants as variables, the comparison stops at
their applications. The aliases are the definitions of the construction at hand that must be
unfolded for the goal to match the term; they should not occur under an application of a
constant made into a variable, since the expanded and unexpanded forms would then have to be
compared there.

The tactic `exact_opaque` of `Langlands.Tactic.ExactOpaque` elaborates `e` without expected type
and checks only the conversion with the constants abstracted; `exact_opaque_unfolding`
elaborates `e` against the goal with the constants already abstracted and the aliases unfolded.

## Use in the Library

- `Langlands.Correspondence.Laumon.FourierFiniteCyclesFactorization` uses it for
  `finiteFourierTargetComparison_eq`.
- `Langlands.Correspondence.Laumon.FourierFiniteCyclesNaturality` uses it for the naturality of
  the finite Fourier comparisons and of the stalk restriction.

In all these uses the derived functors are the constants made into variables.
