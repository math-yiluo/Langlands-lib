# Restrict Fiber Comparison

Module `StacksFrontier.CategoryTheory.Sites.Descent.IsStack.RestrictFiberComparison`.

For the restriction of a fibred category `p` to a full subcategory closed under strongly cartesian
pullback, `CategoryTheory.Functor.pullbackFiberιFiberIso` compares, in the fibre of `p`, the image
of a chosen pullback taken in the subcategory with the chosen pullback taken in `𝒳`. It is natural
in the object and compatible with iterated chosen pullbacks.

## Selected declarations

- `CategoryTheory.Functor.pullbackFiberιIso_inv_fac` (theorem)
- `CategoryTheory.Functor.pullbackFiberιFiberIso_comp_inv` (theorem)
- `CategoryTheory.Functor.pullbackFiberιFiberIso_naturality` (theorem)
- `CategoryTheory.Functor.pullbackFiberιFiberIso` (definition)
- `CategoryTheory.Functor.fiberInclusion_map_pullbackFiberιFiberIso_hom` (theorem)
- `CategoryTheory.Functor.fiberInclusion_map_pullbackFiberιFiberIso_inv` (theorem)
- `CategoryTheory.Functor.pullbackFiberιFiberIso_comp` (theorem)

## Local dependencies

- `StacksFrontier.CategoryTheory.Sites.Descent.IsStack.RestrictMorPresheaf`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Descent/IsStack/RestrictFiberComparison.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
