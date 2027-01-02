# Two Category

Module `StacksFrontier.CategoryTheory.FiberedInGroupoids.TwoCategory`.

Let `𝒞` be a category. The *2-category of categories fibred in groupoids over `𝒞`*
(Stacks 02XS) has as objects the categories over `𝒞` whose structure functor is fibred in
groupoids, as 1-morphisms the functors `G` over `𝒞`, i.e. those with `p' ∘ G = p`, and as
2-morphisms the morphisms of functors `t` with `p'(t_x) = 𝟙 (p x)` for every object `x`.

## Selected declarations

- `CategoryTheory.CatFiberedInGroupoids.isStronglyCartesian_map` (theorem)
- `CategoryTheory.CatFiberedInGroupoids.inclusionFullyFaithful` (definition)
- `CategoryTheory.CatFiberedInGroupoids.homFunctor_comp_p` (theorem)
- `CategoryTheory.CatFiberedInGroupoids.homEquivBasedFunctor` (definition)
- `CategoryTheory.CatFiberedInGroupoids.homEquivBasedNatTrans` (definition)
- `CategoryTheory.CatFiberedInGroupoids` (definition)
- `CategoryTheory.CatFiberedInGroupoids.mk` (definition)
- `CategoryTheory.CatFiberedInGroupoids.isHomLift_app` (theorem)
- `CategoryTheory.CatFiberedInGroupoids.map_app` (theorem)
- `CategoryTheory.CatFiberedInGroupoids.isFiberedInGroupoids` (theorem)
- `CategoryTheory.CatFiberedInGroupoids.inclusion` (definition)
- `CategoryTheory.CatFiberedInGroupoids.based` (definition)
- `CategoryTheory.CatFiberedInGroupoids.homFunctor` (definition)

## Local dependencies

- `StacksCore.CategoryTheory.FiberedInGroupoids`
- `StacksCore.CategoryTheory.FiberedInGroupoidsEquiv`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/FiberedInGroupoids/TwoCategory.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
