# The base-change square for projective space

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism S′ → S, `projectiveSpaceOverMap` is the canonical morphism from projective n-space over S′ to projective n-space over S. It lies over the given base morphism (`projectiveSpaceOverMap_fst`) and commutes with their projections to the integral model (`projectiveSpaceOverMap_snd`). Both properties follow from the two projections of the defining pullback over the terminal scheme.

`isPullback_projectiveSpaceOverMap` proves that the square of this morphism and the two structure morphisms is cartesian, by pullback pasting. No hypothesis on the base morphism is needed. The module docstring also announces the versions for a morphism of base rings and for a field extension, and that the latter map is affine and flat; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceBaseChange/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 4 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.flat_projectiveSpaceFieldExtensionMap`, `AlgebraicGeometry.isAffineHom_projectiveSpaceFieldExtensionMap`, `AlgebraicGeometry.isPullback_projectiveSpaceFieldExtensionMap`, `AlgebraicGeometry.projectiveSpaceFieldExtensionMap`, `AlgebraicGeometry.projectiveSpaceOverMap_comp`, `AlgebraicGeometry.projectiveSpaceOverMap_id`, `AlgebraicGeometry.projectiveSpaceOverRingMap`, `AlgebraicGeometry.projectiveSpaceOverRingMap_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
