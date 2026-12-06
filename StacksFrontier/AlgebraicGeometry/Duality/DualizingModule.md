# Dualizing modules

Module `StacksFrontier.AlgebraicGeometry.Duality.DualizingModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.Duality.IsDualizingModule` means that a sheaf of modules on a locally Noetherian scheme is coherent and, placed in some integer cohomological degree, is a dualizing complex. `Stacks.Duality.IsDualizingRingModule` requires a finite module over a commutative Noetherian ring and the same single-degree dualizing property in the ring-derived category. Both read the derived category at the model `HasDerivedCategory.standard`, a local instance of the file. The degree is existential; neither definition assumes normality, integrality, or dimension two.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B4R](https://stacks.math.columbia.edu/tag/0B4R) | `IsDualizingModule` | dualizing_module_terminology |
| [0B4R](https://stacks.math.columbia.edu/tag/0B4R) | `IsDualizingRingModule` | dualizing_module_terminology |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DualizingModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
