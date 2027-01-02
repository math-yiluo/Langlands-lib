# Filtered Colimits

Module `StacksFrontier.Algebra.Category.CommAlgCat.FilteredColimits`.

The elements of `eventualKernel` are described by an existential over *morphisms* out of `i`
rather than over objects, since in a general filtered category it is the morphism, not the
target, that carries the information.

## Selected declarations

- `CommAlgCat.exists_map_eq_zero` (theorem)
- `CommAlgCat.eventualKernel` (definition)
- `CommAlgCat.mem_eventualKernel_iff` (theorem)
- `CommAlgCat.map_comp_apply` (theorem)
- `CommAlgCat.eventualKernel_eq_ker` (theorem)
- `CommAlgCat.exists_app_eq` (theorem)
- `CommAlgCat.iSup_range_eq_top` (theorem)
- `CommAlgCat.surjective_app` (theorem)
- `CommAlgCat.directed_range` (theorem)
- `CommAlgCat.exists_map_eq` (theorem)

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/Algebra/Category/CommAlgCat/FilteredColimits.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
