# The pointwise flat locus of a morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Flat.PointwiseOpenLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`flat_compHom_iff_flat` says that if a `B`-module `G` is `B`-linearly isomorphic to `B`, then `A`-flatness of `G`, for the action restricted along `φ : A →+* B`, is equivalent to flatness of `φ`. It restricts the linear equivalence to `A`. Applied to the stalk of the structure sheaf this gives `isFlatOverAt_unit_iff_isFlatAt`, the equivalence of flatness of the structure sheaf over the target at `x` (`IsFlatOverAt`) with flatness of the morphism at `x` (`IsFlatAt`). `isOpen_setOf_isFlatAt` then applies the open-locus criterion for flatness of a module over the base to the structure sheaf: for `f : X ⟶ S` locally of finite presentation, the set of points where `f` is flat is open.

The flatness of an open subscheme inside the flat locus, and the flat open neighbourhood of a point of flatness, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Flat/PointwiseOpenLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isOpen_flat_of_isFlatAt`, `AlgebraicGeometry.flat_of_subset_setOf_isFlatAt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
