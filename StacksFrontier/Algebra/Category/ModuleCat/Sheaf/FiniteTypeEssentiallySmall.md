# Essential smallness of finite type module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeEssentiallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space `X` in universe `u`, `Stacks.SheafOfModules.essentiallySmall_isFiniteType` says the sheaves of modules of finite type over its structure sheaf have a set of representatives up to isomorphism in universe `u`. The structure sheaf is viewed as ring-valued by forgetting commutativity. The proof applies the essential smallness theorem for ℵ₀-generated sheaves: finite local generating sets have cardinality at most ℵ₀.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01BC](https://stacks.math.columbia.edu/tag/01BC) | `essentiallySmall_isFiniteType` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FiniteTypeEssentiallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
