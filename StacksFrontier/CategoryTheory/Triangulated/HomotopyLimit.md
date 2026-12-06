# Homotopy limits of inverse sequences

Module `StacksFrontier.CategoryTheory.Triangulated.HomotopyLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an inverse sequence `F : ℕᵒᵖ ⥤ D` in a pretriangulated category whose terms have a product `P`, `IsDerivedLimit F K` says that `K` occurs in a distinguished triangle `K ⟶ P ⟶ P ⟶ K⟦1⟧` for some outer maps. The component of the middle arrow at index `n` is projection to term `n` minus projection to term `n + 1` followed by the transition map. By `exists_isDerivedLimit`, such a derived limit exists: complete this difference map to a distinguished triangle and rotate (`distinguished_cocone_triangle₁`). The file proves existence only, not uniqueness up to isomorphism, and a derived limit is not an ordinary limit.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08TC](https://stacks.math.columbia.edu/tag/08TC) | `IsDerivedLimit` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/HomotopyLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
