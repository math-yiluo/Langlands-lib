# Filtered indexing of distinguished triangles

Module `StacksFrontier.CategoryTheory.Triangulated.Localization.IndexCategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a distinguished triangle T in a pretriangulated category and a saturated multiplicative system W compatible with the triangulation. Consider the full category of arrows from T to distinguished triangles with all three components in W, supplied as an object property with that membership condition. By `CategoryTheory.MorphismProperty.IsSaturated.isFiltered_and_final_component`, it is filtered, and evaluation at each vertex X of T is final into the category of W-arrows out of X. The left Ore condition gives the necessary squares on components (`exists_leftSquare`). Completing one edge to a distinguished triangle, then rotating, supplies the corresponding extensions on the vertices; cancellation gives further targets for agreement of parallel maps. These common targets and equalizers establish filteredness and finality.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05R9](https://stacks.math.columbia.edu/tag/05R9) | `CategoryTheory.MorphismProperty.IsSaturated.isFiltered_and_final_component` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.2.2.1 | `CategoryTheory.MorphismProperty.IsSaturated.isFiltered_and_final_component` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/Localization/IndexCategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
