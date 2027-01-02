# Gerbe Iso Classes

Module `StacksFrontier.AlgebraicGeometry.Stacks.GerbeIsoClasses`.

For an algebraic stack already known to be a gerbe on the specified big fppf site, the sheafification of fibrewise isomorphism classes is represented by an algebraic space. The comparison with the original gerbe morphism is part of the conclusion. The flat inertia criterion in Stacks 06QJ is a separate input.

## Selected declarations

- `AlgebraicGeometry.Stack.AlgebraicStacks.sheafifiedIsoClasses` (definition)
- `AlgebraicGeometry.Stack.AlgebraicStacks.exists_algebraicSpace_isGerbeOver_isoClasses` (theorem)
- `AlgebraicGeometry.Stack.AlgebraicStacks.isIso_sheafifyLift_of_isLocallyInjective_of_isLocallySurjective` (theorem)
- `AlgebraicGeometry.Stack.AlgebraicStacks.isoClassPresheaf` (definition)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.Stacks.Gerbe`
- `StacksFrontier.AlgebraicGeometry.Stacks.PresheafFibredCategory`
- `StacksFrontier.CategoryTheory.FiberedCategory.PresheafElementsEquivalence`
- `StacksFrontier.CategoryTheory.Sites.Gerbe.IsoClasses`
- `StacksFrontier.CategoryTheory.Sites.Sheafification.InjectiveSurjective`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Stacks/GerbeIsoClasses.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
