# Perfect closures in a tower of fields

Module `StacksCore.FieldTheory.PurelyInseparable.PerfectClosure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For fields in a scalar tower `F → E → K`, `perfectClosure.algebra` is a high-priority instance equipping `perfectClosure F K` with an algebra structure over `perfectClosure F E`. It restricts the canonical `F`-algebra homomorphism `E → K` using `perfectClosure.map_le_of_algHom`. The tower is required; no normality hypothesis is imposed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [030M](https://stacks.math.columbia.edu/tag/030M) | `perfectClosure` |  |
| [09HE](https://stacks.math.columbia.edu/tag/09HE) | `perfectClosure` | 1 |
| [030M](https://stacks.math.columbia.edu/tag/030M) | `perfectClosure.isPurelyInseparable` | First part of 2 |
| [030M](https://stacks.math.columbia.edu/tag/030M) | `separableClosure_inf_perfectClosure` | First part of 3 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/FieldTheory/PurelyInseparable/PerfectClosure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `eq_perfectClosure`, `instIsScalarTowerSubtypeMemIntermediateFieldPerfectClosure_stacksCore`, `instIsSeparableSubtypeMemIntermediateFieldPerfectClosureOfNormal_stacksCore`, `perfectClosure.isGalois`, `perfectClosure_eq_fixedField_top_of_normal`, `perfectClosure_le`, `perfectClosure_le_iff`, `separableClosure_sup_perfectClosure`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
