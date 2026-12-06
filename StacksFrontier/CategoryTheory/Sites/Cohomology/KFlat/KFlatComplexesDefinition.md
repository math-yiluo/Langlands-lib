# K-flat complexes on a ringed site

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.KFlatComplexesDefinition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A complex K of module sheaves is K-flat (`Stacks.SheafOfModules.KFlat`) when total tensor with K in the right variable takes each acyclic complex F to an acyclic complex Tot(F ⊗ K). The file gives this condition in the concrete tensor-complex notation of Tag 06YN, on a site with sheafification of abelian sheaves, additive tensor products and existing tensor-product total complexes. Since that tensor complex is by definition the total complex for the abstract tensor bifunctor, `kFlat_iff_kFlatBifunctor` identifies it, by `Iff.rfl`, with the K-flatness predicate used by the general total-complex lemmas.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YN](https://stacks.math.columbia.edu/tag/06YN) | `_root_.Stacks.SheafOfModules.KFlat` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/KFlatComplexesDefinition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
