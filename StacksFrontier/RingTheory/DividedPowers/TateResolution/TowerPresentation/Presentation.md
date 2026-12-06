# Graded divided-power polynomial presentations from a mapping property

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.TowerPresentation.Presentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`HasVariableMappingProperty` asks that every algebra map `f` from the coefficients into degree zero of a graded divided-power algebra `E`, together with a value `t j` of degree `j.1 + 1` for each variable, extend to a ring map `C →+* E` sending `ι p` to `f p` and `T j` to `t j`, preserving degrees and commuting with divided powers on the positive even part. Only existence is asked, and `E` ranges over graded divided-power algebras whose carrier lives in the universe of `C`.

`stageCoefficient` is the coefficient map into a finite-variable stage, and `varDeg` gives the variables indexed by `Jdx n` the degree `n + 1`. `stageToOddVariableHom` and `stageToEvenVariableHom` are the coefficient morphisms from a stage into its odd and even one-variable extensions (Tags 09PH and 09PI).

`gradedDividedPowerPolynomialOfMappingProperty` assumes `IsHomogeneousVariableFamily`, the degree witness `hdeg`, an injective coefficient map, finite support of every element in some stage, and the mapping property. It builds a `GradedDividedPowerPolynomial` presentation whose successor clause identifies the stage enlarged by one variable with the odd or even one-variable extension of the stage. The comparison is onto by generation; applying the mapping property with the one-variable extension as target gives a left inverse, hence injectivity.

The module docstring also announces the application to the lifted algebra, which is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/TowerPresentation/Presentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 10 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
