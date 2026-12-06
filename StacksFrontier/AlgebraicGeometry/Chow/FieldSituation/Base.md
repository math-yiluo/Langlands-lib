# The Chow base situation over a field

Module `StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k, `isUniversallyCatenary_spec_of_field` gives universal catenarity of Spec k by catenarity of schemes locally of finite type over k. `fieldDimensionFunction` is zero at its unique point; the strict specialization and immediate-step axioms are vacuous. The Noetherian spectrum, universal catenarity and that dimension function give `fieldChowSituation`. Its dimension function is identically zero by `fieldChowSituation_dimensionFunction`.

The module docstring also lists the nonemptiness of this base and the existence of a Chow situation as results; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02QM](https://stacks.math.columbia.edu/tag/02QM) | `fieldChowSituation` | the spectrum of a field with the zero dimension function is a Situation 02QL |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/FieldSituation/Base.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Chow.coe_fieldChowSituation_dimensionFunction`, `Stacks.Chow.nonempty_chowSituation`, `Stacks.Chow.nonempty_fieldChowSituation_base`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
