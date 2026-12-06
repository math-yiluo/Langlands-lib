# Constant fractions under the Čech sections comparison

Module `StacksFrontier.RingTheory.LocalCohomology.SectionsIso.Reduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Fin r → R` generate the ideal I (`Ideal.span (Set.range f) = I`) and let U be Spec R minus V(I). `kerCechDOneEquivComplementGlobalSections_moduleSectionsMk`: if every singleton coordinate of a degree-one Čech cocycle is the fraction m/1, for one m in M, then its image under the comparison `kerCechDOneEquivComplementGlobalSections` with the sections of M̃ on U is the section induced by m. The two sections have equal restrictions to every D(fᵢ), and these opens cover U.

The module docstring also announces a construction of localization triangle data, which the file does not hold.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/SectionsIso/Reduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.localizationTriangleDataOfCechHomologyComparison`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
