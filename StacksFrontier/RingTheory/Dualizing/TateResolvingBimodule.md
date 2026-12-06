# The Tate resolving bimodule computes derived Hom

Module `StacksFrontier.RingTheory.Dualizing.TateResolvingBimodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a differential graded `R`-algebra `E`, `Dualizing.resolvingBimodule E` has as underlying right module the complex `E^•` over `R` placed in degree zero. `Dualizing.ComputesDerivedHom` for it says that `Hom^•_R(E^•, R)` computes `R Hom(E^•, R)` (hypothesis (2) of Stacks, Tag 0BZ0).

## Main results

- `Dualizing.leftOrthogonal_acyclic_resolvingBimodule`: given coordinates `E.A ≃ₗ[R] ⨁ m, ⨁ (_ : I m), R` such that homogeneity in cohomological degree `n` means vanishing of coordinates outside homological degree `-n`, and the differential of an element supported in degrees `< k` is supported in degrees `< k - 1`, the module `E^•` is left orthogonal to the acyclic modules. This is `DifferentialGradedModule.leftOrthogonal_acyclic_of_exhaustiveCellCoords` for these coordinates.
- `Dualizing.computesDerivedHom_of_leftOrthogonal` (Tag 0BYW): that orthogonality gives `ComputesDerivedHom (resolvingBimodule E)`.
- `DividedPowers.TateResolution.computesDerivedHom_resolvingBimodule_regraded`: for an `ℕ`-graded algebra with free homogeneous pieces and a differential of degree `-1`, the resolving bimodule of `regradedDifferentialGradedAlgebra 𝒜 d` computes derived Hom.
- `DividedPowers.TateResolution.Resolution.computesDerivedHom_resolvingBimodule`: the same for `T.regradedAlgebra` of a Tate resolution `T`, whose pieces are free by its `free` field.

For the regraded case the coordinates are `DividedPowers.TateResolution.gradeCoords 𝒜`, obtained from a chosen basis of each `𝒜 n` (`DividedPowers.TateResolution.gradeCoordEquiv`); the conditions follow because `d` lowers the homological degree by one (`DividedPowers.TateResolution.decompose_d_eq_zero`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/TateResolvingBimodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 17 are kept. The 1 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.Resolution.computesDerivedHom_resolvingBimoduleFin`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
