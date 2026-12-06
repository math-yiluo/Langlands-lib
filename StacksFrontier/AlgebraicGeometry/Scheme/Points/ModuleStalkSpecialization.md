# Localizing sections to a module stalk

Module `StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The stalk of a sheaf of modules at x carries its module structure over `𝒪_{X,x}` (`stalkModule`), and over the sections on any neighborhood U by the germ map (`sectionsStalkModule`); these are definitions to be introduced with `letI`, not instances. The germ map on module sections is Γ(X, U)-linear (`germₗ`). For a quasi-coherent sheaf F, an affine open U and x ∈ U, `isLocalizedModule_germₗ` identifies F_x as the localization of Γ(F, U) at the prime corresponding to x.

The proof checks the three conditions of a localization: functions outside the prime act invertibly, because `𝒪_{X,x}` is the localization of Γ(X, U) at that prime; every germ becomes a germ of a section on U after multiplication by one such function; and two sections with equal germs agree after multiplication by such a function. The last two use that sections over a basic open of U are a localization of sections over U.

The module docstring announces that the specialization map of stalks is a localization at a prime; that comparison is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/Points/ModuleStalkSpecialization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 10 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
