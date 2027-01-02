# Of Fiber

Module `StacksFrontier.CategoryTheory.Sites.Descent.IsStack.OfFiber`.

The chosen pullbacks of a single object `x` of the fibre over `U`, glued by the canonical
comparisons `CategoryTheory.Functor.pullbackFiberComparison`, form a descent datum
(`CategoryTheory.Functor.SieveDescentDatum.ofFiber`, Mathlib's
`CategoryTheory.Pseudofunctor.DescentData.ofObj`), and it is effective. Composing these canonical
comparisons with the base change of an automorphism `α` of `x` instead gives a family of gluing
isomorphisms that satisfies the cocycle condition only when `α` is the identity.

## Selected declarations

- `CategoryTheory.Functor.SieveDescentDatum.ofFiber` (definition)
- `CategoryTheory.Functor.SieveDescentDatum.ofFiber_isEffective` (theorem)

## Local dependencies

- `StacksCore.Tactic.EgaSgaAttribute`
- `StacksFrontier.CategoryTheory.Sites.Descent.IsStack.SieveDescentDatum`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Descent/IsStack/OfFiber.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 52 · sga "3 IV 2.1" "canonical descent datum" — `noncomputable def ofFiber (x : p.Fiber U) (R : Sieve U) : SieveDescentDatum p R where`
