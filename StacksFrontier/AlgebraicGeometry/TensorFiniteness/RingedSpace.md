# Tensor products of finite-type sheaves

Module `StacksFrontier.AlgebraicGeometry.TensorFiniteness.RingedSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`tensorSheaf_isFiniteType`: the tensor product of two finite-type sheaves of modules on a ringed space is finite type. The proof passes to the ringed site of opens, where the finite-type properties of the factors transfer to the structure ring spelling used for tensoring, and applies the finite-type tensor result of another file there (Tag 03L6). The module docstring also announces clauses (1) and (7) of Tag 01CE, local generation by sections and local freeness of the tensor product, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CE](https://stacks.math.columbia.edu/tag/01CE) | `tensorSheaf_isFiniteType` | tensor_finite_type |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorFiniteness/RingedSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.isLocallyFree_ringSheaf_ringedSite`, `AlgebraicGeometry.SheafOfModules.tensorSheaf_isLocallyFree`, `AlgebraicGeometry.SheafOfModules.tensorSheaf_nonempty_localGeneratorsData`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
