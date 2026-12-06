# A bounded subcomplex containing selected sections

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.SmallSubcomplexesOfSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_subcomplex_containing_sections_of_size_le` (Tag 0GYX): for a sheaf of rings R on a category C with the chaotic topology ⊥, a specified family of sections Ω of a complex F of R-modules lies in a monic subcomplex H ⟶ F with `complexSectionSize H ≤ max κ (sectionFamilySize Ω)`, for a constant κ depending only on C and R. Here `complexSectionSize` counts all sections of a complex in all degrees over all objects and `sectionFamilySize` counts the family. The terms are spans of the restrictions of the selected sections and of their differentials. Naturality of the differentials and d² = 0 give closure under the differential. Counting arrows, ring sections, indexed generators and finite linear combinations gives the bound, with κ the maximum of ℵ₀ and the numbers of pairs (degree, object), of arrows of C and of ring sections. The construction does not assert that the inclusion is a quasi-isomorphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GYX](https://stacks.math.columbia.edu/tag/0GYX) | `exists_subcomplex_containing_sections_of_size_le` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/SmallSubcomplexesOfSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
