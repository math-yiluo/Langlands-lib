# Representability

Module `StacksFrontier.AlgebraicGeometry.Stacks.Representability`.

Let `S` be a scheme contained in a big fppf site `B`. A category fibred in groupoids over the
big fppf site of `S` is *representable by an algebraic space* (Stacks 04SV) when it is
equivalent, over that site, to the category attached to the sheaf of points of an algebraic
space over `S`. A 1-morphism of categories over that site is *representable by algebraic
spaces* (Stacks 02ZW) when its 2-fibre product with every scheme-valued point of the target is
representable by an algebraic space over that scheme.

## Selected declarations

- `AlgebraicGeometry.Stack.iteratedSliceBackward_mapIso` (definition)
- `AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpace` (definition)
- `AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces` (definition)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.CategoryTheory.FiberedCategory.OfPresheaf`
- `StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.Criterion`
- `StacksFrontier.CategoryTheory.FiberedInGroupoids.TwoCategory`
- `StacksFrontier.CategoryTheory.TwoFibreProductOver`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Spaces.Basic`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Stacks/Representability.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
