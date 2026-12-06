# A finite basic-open cover of an affine overlap

Module `StacksFrontier.AlgebraicGeometry.LimitApproxFunctor.Shrinking`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion j : V ↪ Y with V quasi-compact and Y affine, `AlgebraicGeometry.exists_fin_basicOpen_le_opensRange` gives finitely many global functions g l on Y such that each D(g l) lies in the image of j and their union covers that image. The image is quasi-compact by continuity, and the basic opens of an affine scheme form a basis, so the basis cover admits a finite subcover. The application to a stage of a limit system, announced in the module docstring, is not in this file. The file cites Stacks Project Tags 07RN and 01Z9.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxFunctor/Shrinking.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_fin_stage_isOpenImmersion_toSpecΓ_comp_SpecMap_snd`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
