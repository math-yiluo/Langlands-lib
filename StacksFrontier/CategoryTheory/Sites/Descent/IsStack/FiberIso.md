# Fiber Iso

Module `StacksFrontier.CategoryTheory.Sites.Descent.IsStack.FiberIso`.

An isomorphism of a fibre is an isomorphism of `𝒳` lying over an identity
(`CategoryTheory.Functor.Fiber.isoMk`), and two cartesian lifts of one morphism at one object are
canonically isomorphic in the fibre (`CategoryTheory.Functor.fiberIsoOfCartesian`). Two morphisms
of a fibre into the domain of a cartesian morphism agree as soon as their composites with it do
(`CategoryTheory.Functor.fiber_hom_ext_of_cartesian`).

## Selected declarations

- `CategoryTheory.Functor.fiberIsoOfCartesian_hom_fac` (theorem)
- `CategoryTheory.Functor.Fiber.fiberInclusion_map_isoMk_inv` (theorem)
- `CategoryTheory.Functor.fiberIsoOfCartesian` (definition)
- `CategoryTheory.Functor.fiberIsoOfCartesian_inv_fac` (theorem)
- `CategoryTheory.Functor.Fiber.isoMk` (definition)
- `CategoryTheory.Functor.fiberIsoOfCartesian_self` (theorem)
- `CategoryTheory.Functor.Fiber.fiberInclusion_map_isoMk_hom` (theorem)
- `CategoryTheory.Functor.fiber_hom_ext_of_cartesian` (theorem)

## Local dependencies

- `StacksFrontier.CategoryTheory.Sites.Descent.IsStack.PullbackFiber`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Descent/IsStack/FiberIso.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
