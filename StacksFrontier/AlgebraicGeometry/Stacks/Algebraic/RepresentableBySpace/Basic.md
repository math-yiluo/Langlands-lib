# Basic

Module `StacksFrontier.AlgebraicGeometry.Stacks.Algebraic.RepresentableBySpace.Basic`.

A category fibred in groupoids over the big fppf site of a scheme `S` is *representable by an
algebraic space* when it is equivalent, over that site, to the category attached to the sheaf
of points of an algebraic space over `S`.

## Selected declarations

- `AlgebraicGeometry.Stack.presheafMapOfBasedFunctor` (definition)
- `AlgebraicGeometry.IsRepresentableByAlgebraicSpace` (definition)
- `AlgebraicGeometry.Stack.elementSection_naturality` (theorem)
- `AlgebraicGeometry.Stack.presheaf_hom_ext` (theorem)
- `AlgebraicGeometry.Stack.heq_of_subsingleton_family` (theorem)
- `AlgebraicGeometry.Stack.elementSection` (definition)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.CategoryTheory.FiberedCategory.OfPresheaf`
- `StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.Criterion`
- `StacksFrontier.CategoryTheory.FiberedInGroupoids.TwoCategory`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Spaces.Basic`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Stacks/Algebraic/RepresentableBySpace/Basic.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
