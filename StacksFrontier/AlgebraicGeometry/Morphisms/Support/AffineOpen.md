# Support of sections on an affine open

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Support.AffineOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module on a scheme, support on an affine open is detected by the module of sections there.

`AlgebraicGeometry.Scheme.Modules.mem_support_sections_iff_mem_supp` takes a quasi-coherent module sheaf F on X, an affine open U, and a point x of U. The prime of Γ(X, U) corresponding to x belongs to `Module.support` of Γ(F, U) exactly when x belongs to `SheafOfModules.supp F`.

The proof restricts F to the affine chart, identifies the restriction with the sheaf associated to its module of sections, and compares the stalk to localization of that module at the prime. Both supports test whether this localization is nonzero.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [056I](https://stacks.math.columbia.edu/tag/056I) | `mem_support_sections_iff_mem_supp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Support/AffineOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
