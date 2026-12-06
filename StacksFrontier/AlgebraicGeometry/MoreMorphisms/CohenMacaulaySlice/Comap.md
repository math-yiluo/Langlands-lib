# Extending the ideal of an affine closed subscheme

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.Comap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.AlgebraicGeometry.comap_ofIdealTop`: when an ideal sheaf on an affine target is associated to an ideal of global functions, its inverse image under a scheme morphism is the ideal sheaf associated to the extended ideal under the global-section map. The comparison is checked on affine opens of the source, where extension of ideals commutes with the relevant restrictions. Two auxiliary lemmas, `ideal_map_heq` and `restriction_comp_heq`, transport images of ideals and restriction maps along equalities of rings and of opens.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/Comap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
