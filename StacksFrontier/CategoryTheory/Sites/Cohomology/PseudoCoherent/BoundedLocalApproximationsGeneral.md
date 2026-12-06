# Strict perfection preserved under restriction along a site arrow

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.BoundedLocalApproximationsGeneral`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a site arrow \(g:V\to U\), `restrictComplexAlongGeneral` applies restriction of module sheaves between the two slices degreewise, with the section universe independent of the site universes. `isStrictlyPerfect_restrictComplexAlong_general` preserves strict perfection using the finite-colimit-preserving restriction and its comparison of the rank-one units: finite free summands and boundedness are preserved. The finite-colimit result uses the stated sheafification conditions on slices.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/BoundedLocalApproximationsGeneral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
