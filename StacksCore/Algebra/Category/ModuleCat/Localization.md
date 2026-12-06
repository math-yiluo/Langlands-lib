# Scalar towers for modules over a localization

Module `StacksCore.Algebra.Category.ModuleCat.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `S` a submonoid. A `Localization S`-module `M` restricted along `R → Localization S` carries an `IsScalarTower R (Localization S)` instance on the restricted carrier, the anonymous instance `ModuleCat.instIsScalarTowerLocalizationCarrierObjRestrictScalarsAlgebraMap_stacksCore`. The instance applies `IsScalarTower.of_algebraMap_smul`: the restricted action agrees with the action through the algebra map by definition.

The module docstring announces an equivalence of categories for modules over a localization; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/Algebra/Category/ModuleCat/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 1 are kept. The 31 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
