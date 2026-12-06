# Localization of quasi-coherent sections on a basic open

Module `StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent sheaf F, an affine open U and a function g on U, `basicOpenSectionsBaseChangeIso` identifies sections over D(g) with scalar extension of sections over U to the functions on D(g). It uses the affine pullback formula for the identity map, followed by the comparison of pullback along the identity with the original sheaf. The isomorphism sends 1 ⊗ a to restriction of a.

The ring of functions on D(g) is the localization of the functions on U at g. Consequently `isLocalizedModule_restrict_basicOpen` proves the localization property for a linear map given by restriction, with the specified restricted scalar structure and compatible scalar tower.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasicoherentBasicOpen/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
