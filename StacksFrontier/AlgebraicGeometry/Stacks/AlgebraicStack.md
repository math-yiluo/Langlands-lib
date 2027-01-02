# Algebraic Stack

Module `StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack`.

The object and morphism universes of the total category of the stack are independent of those of
the site, and 1-morphisms are `CategoryTheory.BasedFunctor`s, so the presenting scheme retains the
universes of the site. The universe arguments of
`AlgebraicGeometry.Stack.IsAlgebraicStack` are, in order, the scheme universe, the descent
universe of the second conjunct of the stack condition, and then the stack's morphism and object
universes.

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.Spaces.Flat`
- `StacksFrontier.AlgebraicGeometry.Spaces.SmallerBase`
- `StacksFrontier.AlgebraicGeometry.Spaces.Smooth`
- `StacksFrontier.AlgebraicGeometry.Stacks.SecondDiagonal`
- `StacksFrontier.CategoryTheory.FiberedInGroupoids.TwoCategory`
- `StacksFrontier.CategoryTheory.Sites.Stack.Groupoid`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Stacks/AlgebraicStack.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
