# A free stalk is relatively flat over a flat base map

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.FreeStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let a morphism of schemes be flat. If a module's stalk at a source point is free over the local ring of the source, that module is flat over the base at the point (`isFlatOverAt_of_free_stalk`). The source local ring is flat over the base local ring by the flatness of the morphism; the free stalk is flat over the source local ring. Transitivity in this scalar tower gives relative flatness. No finite rank assumption is needed.

The statement on the pullback of a finite coproduct of copies of the structure sheaf that the module docstring announces is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/FreeStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isFlatOver_pullback_coproductUnit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
