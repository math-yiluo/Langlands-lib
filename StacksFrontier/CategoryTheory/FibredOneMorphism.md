# Fibred One Morphism

Module `StacksFrontier.CategoryTheory.FibredOneMorphism`.

Mathlib has `Functor.IsStronglyCartesian` and `Functor.IsFibered` but no predicate for a
morphism of fibred categories, so it is defined here as `Functor.IsFibredOneMorphism`,
once, as the shared vocabulary of the Section 4.33 and 4.34 results (the 2-fibre product
of Stacks 02XQ, the amelioration of Stacks 08NF, the inertia of Stacks 034H). Being
strictly over `𝒞` is already enough to transport the weaker predicate `IsHomLift` along
`G`, which is `isHomLift_map_of_comp_eq`.

## Selected declarations

- `CategoryTheory.Functor.IsFibredOneMorphism.map_isHomLift` (theorem)
- `CategoryTheory.Functor.IsFibredOneMorphism` (inductive)
- `CategoryTheory.Functor.IsFibredOneMorphism.id` (theorem)
- `CategoryTheory.Functor.IsFibredOneMorphism.comp` (theorem)
- `CategoryTheory.Functor.isHomLift_map_of_comp_eq` (theorem)

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/FibredOneMorphism.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
