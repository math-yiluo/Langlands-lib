# To Sieve

Module `StacksFrontier.CategoryTheory.Sites.Stack.StackBridge.ToSieve`.

Each arrow of the generated sieve is factored through a member of the family — the factorization is
a choice, and the result does not depend on it up to the gluing isomorphisms — and the object
attached to it is the chosen pullback along that factorization. The gluing isomorphisms are the
transported `CategoryTheory.Functor.DescentDatum.glue` of the family datum, so the cocycle
condition is `CategoryTheory.Functor.DescentDatum.glue_trans` and compatibility with base change is
`CategoryTheory.Functor.DescentDatum.glue_baseChange`.

## Selected declarations

- `CategoryTheory.Functor.DescentDatum.toSieve_obj` (theorem)
- `CategoryTheory.Functor.DescentDatum.isEffective_of_hasEffectiveDescent` (theorem)
- `CategoryTheory.Functor.DescentDatum.pullbackFiberHom_kappa` (theorem)
- `CategoryTheory.Functor.DescentDatum.kappa` (definition)
- `CategoryTheory.Functor.DescentDatum.toSieve` (definition)
- `CategoryTheory.Functor.DescentDatum.toSieve_iso` (theorem)
- `CategoryTheory.Functor.DescentDatum.glueIso_comp_kappa` (theorem)

## Local dependencies

- `StacksFrontier.CategoryTheory.Sites.Stack.StackBridge.DescentDatum`
- `StacksFrontier.CategoryTheory.Sites.Stack.StackBridge.IsomSheaf`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Stack/StackBridge/ToSieve.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
