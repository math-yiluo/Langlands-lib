# Pullback Fiber Comp

Module `StacksFrontier.CategoryTheory.Sites.Descent.IsStack.PullbackFiberComp`.

The chosen pullback of `f^* y` along `ε` is a cartesian lift of `ε ≫ f` at `y`, hence canonically
isomorphic to the chosen pullback along the composite. The comparison is taken along a *named*
morphism equal to `ε ≫ f` (`CategoryTheory.Functor.pullbackFiberCompIso'`) so that its target can
be the chosen pullback along a morphism given by other means, with
`CategoryTheory.Functor.pullbackFiberCompIso` the case of the composite itself.

## Selected declarations

- `CategoryTheory.Functor.pullbackFiberComparison_hom_fac` (theorem)
- `CategoryTheory.Functor.isCartesian_pullbackMap_comp_pullbackMap` (theorem)
- `CategoryTheory.Functor.pullbackFiberCompIso_pentagon` (theorem)
- `CategoryTheory.Functor.pullbackFiberHom_comp_base` (theorem)
- `CategoryTheory.Functor.pullbackFiberCompIso_hom_fac` (theorem)
- `CategoryTheory.Functor.pullbackFiberCompIso'_hom_fac` (theorem)
- `CategoryTheory.Functor.pullbackFiberCompIso` (definition)
- `CategoryTheory.Functor.pullbackFiberComparison` (definition)
- `CategoryTheory.Functor.pullbackFiberCompIso_inv_fac` (theorem)
- `CategoryTheory.Functor.pullbackFiberCompIso'_inv_fac` (theorem)
- `CategoryTheory.Functor.pullbackFiberIdIso_hom_fac` (theorem)
- `CategoryTheory.Functor.pullbackFiberCompIso'` (definition)
- `CategoryTheory.Functor.pullbackFiberCompIso'_pentagon` (theorem)
- `CategoryTheory.Functor.pullbackFiberComparison_self` (theorem)

## Local dependencies

- `StacksFrontier.CategoryTheory.Sites.Descent.IsStack.PullbackFiberHom`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Descent/IsStack/PullbackFiberComp.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
