# Objectwise flat presheaves of modules are flat

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.ObjectwiseFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a category `C` and `F` a presheaf of `O`-modules. If every `F(U)` is a flat `O(U)`-module, then `F` is flat: tensoring on the right with `F` is an exact endofunctor of presheaves of modules.

- `sectionTensorRight R M`: the functor `N ↦ N ⊗_R M` on `ModuleCat R`, built directly so that the ring and the modules may live in different universes.
- `AlgebraicGeometry.SheafOfModules.PresheafOfModules.isFlat_of_objectwise_flat`: the theorem above, with hypothesis `Module.Flat (O U) (F U)` for every `U`.

## Proofs

Finite limits and colimits of presheaves of modules are computed objectwise, and the evaluation functors jointly reflect them. Over each object the tensor functor is `sectionTensorRight`, which is exact by Mathlib's `Module.Flat.rTensor_exact`.

## Watch for

- `IsFlat` is the library's notion: exactness of tensoring on the right (Tag 03ER part (1)), not a Mathlib definition.
- Only objectwise flat ⇒ flat is proved, not the converse.
- The ring universe and the module universe are independent.

## References

Tag 03ES, Tag 03ER.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03ES](https://stacks.math.columbia.edu/tag/03ES) | `isFlat_of_objectwise_flat` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/ObjectwiseFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
