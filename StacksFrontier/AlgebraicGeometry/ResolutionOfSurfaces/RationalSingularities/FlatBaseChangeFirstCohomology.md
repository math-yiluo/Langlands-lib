# Local flat base change of first cohomology vanishing

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.FlatBaseChangeFirstCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`flatBaseChangeFirstCohomologyVanishing` proves the statement `FlatBaseChangeFirstCohomologyVanishing`: let `g : X′ ⟶ X` be proper and `Y` its base change along `Spec 𝒪_{X,x} ⟶ X`; if `R¹g_*𝒪_{X′}` is zero, then `H¹(Y, 𝒪_Y)` is zero. The map from the local spectrum is flat, so the first higher direct image on the local base is the pullback of the original one. Since the new base is affine, taking its global sections identifies this zero module with first cohomology on Y.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/FlatBaseChangeFirstCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
