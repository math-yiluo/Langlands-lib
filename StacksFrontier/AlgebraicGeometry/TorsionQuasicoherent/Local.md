# Quasi-coherence from localization on basic opens

Module `StacksFrontier.AlgebraicGeometry.TorsionQuasicoherent.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isQuasicoherent_spec_of_isLocalizedModule` treats a module sheaf on Spec R: if restriction to each D(a) exhibits localization away from a of the module of global sections, the sheaf is quasi-coherent. The localization hypothesis makes the comparison from the associated module sheaf an isomorphism.

For an affine open U ⊆ X, `isQuasicoherent_restrict_fromSpec` transports this test under the spectrum chart by identifying restrictions and their scalar actions. `isQuasicoherent_of_isLocalizedModule_restrictₗ` applies the test on the affine cover when the localization condition holds for every affine open and its basic opens. The theorem provides the sufficient direction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TorsionQuasicoherent/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
