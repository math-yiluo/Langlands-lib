# The DG category of right differential graded modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DGCategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring R, `DifferentialGradedModule.homogeneousMapSubmodule` consists of the right A-linear maps L → M of right DG modules sending Lⁱ into Mⁱ⁺ⁿ in degree n. `HomogeneousMap` denotes this R-module. `homogeneousMapDifferential` is D(f) = d_M f − (−1)ⁿ f d_L, `homogeneousMapComp` is ordinary composition adding degrees, and `homogeneousMapId` is the degree-zero identity.

`dgCategory` assembles these operations. The two module Leibniz formulas give right A-linearity of D(f); expanding the commutator gives D² = 0 and the signed Leibniz rule for composition. The structure `DGCategoryData` records a DG category with identifications of its objects and Hom pieces with DG modules and homogeneous maps, satisfying these formulas; `dgCategoryData` builds it from `dgCategory` with the identity identifications. Right A-linearity of f itself carries no sign.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LC](https://stacks.math.columbia.edu/tag/09LC) | `homogeneousMapSubmodule` | differential_graded_category_of_differential_graded_modules |
| [09LC](https://stacks.math.columbia.edu/tag/09LC) | `dgCategoryData` | differential_graded_category_of_differential_graded_modules |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DGCategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
