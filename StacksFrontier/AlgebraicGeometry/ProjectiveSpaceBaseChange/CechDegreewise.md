# Base change of sections on affine opens

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.CechDegreewise`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a cartesian square Y → X over T → S, `sectionsBaseChangeMap` sends a tensor b ⊗ a of a global function on T and a section of F on an open U of X to b times the pullback section on the inverse image of U. Theorem `bijective_sectionsBaseChangeMap_of_isAffineOpen` proves bijectivity if both bases are affine, F is quasi-coherent, and U is affine; no flatness hypothesis is imposed.

The proof identifies the coordinate ring on the inverse image with the appropriate pushout of rings and applies the affine section formula for pullback of quasi-coherent modules. The comparison commutes with restriction by `sectionsBaseChangeMap_comm_res`, even before using the affine hypotheses. The module docstring also announces the specialisation to finite intersections of standard charts of projective space; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceBaseChange/CechDegreewise.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveCohomology.bijective_sectionsBaseChangeMap_iInf_chart`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
