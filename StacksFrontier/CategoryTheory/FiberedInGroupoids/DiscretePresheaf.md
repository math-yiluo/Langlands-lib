# Discrete Presheaf

Module `StacksFrontier.CategoryTheory.FiberedInGroupoids.DiscretePresheaf`.

A type becomes a groupoid by taking its discrete category, and a map of types becomes a
functor between the discrete categories. This is Mathlib's `CategoryTheory.typeToCat`
corestricted to groupoids, which is what turns a set-valued presheaf into a presheaf of
groupoids and so into a category fibred in groupoids whose fibres are discrete.

## Selected declarations

- `CategoryTheory.typeToGrpd` (definition)

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/FiberedInGroupoids/DiscretePresheaf.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
