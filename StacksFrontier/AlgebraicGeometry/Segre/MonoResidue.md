# A conditional monomorphism criterion for the Segre map

Module `StacksFrontier.AlgebraicGeometry.Segre.MonoResidue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If every Segre chart `nonvanishingChart (segreModule n m) (segreSections n m k)` is affine and every chart ring map `chartHom` (sending `Z_{ab}` to the ratio `Z_{ab} / Z_{ij}`) is surjective, then the Segre morphism `segreMorphism n m : ℙⁿ_ℤ ×_{Spec ℤ} ℙᵐ_ℤ ⟶ ℙ^{nm+n+m}_ℤ` is a monomorphism (`AlgebraicGeometry.Segre.mono_segreMorphism_of_chart`). The proof applies `Stacks.ProjectiveSpaceSections.mono_morphismAtUniverse` to the Segre data, the covering hypothesis being `iSup_nonvanishingChart_segreSections_eq_top`. Neither chart hypothesis is discharged in this file. The module docstring also announces the consequence for `HasSegreMonoZ`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Segre/MonoResidue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Segre.hasSegreMonoZ_of_chart`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
