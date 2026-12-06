# Constructing the derived tensor on a small ringed site

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceOnARingedSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The construction `derivedTensorProductConstruction` descends the total tensor along the K-flat localizations in both arguments. It packages the comparisons when either representative is K-flat and the natural map from derived to ordinary total tensor for arbitrary cochain representatives. It descends the compatible integer shifts and obtains triangulated exactness in both variables. The right one-sided comparison also serves as the two-sided one, and the left comparison is the canonical map `toTensor`, invertible when the left factor is K-flat. The datum `canonicalDerivedTensorProduct` is this construction made opaque with `irreducible_def`, with defining equation `canonicalDerivedTensorProduct_def`; `derivedTensorProductFunctor` is its underlying bifunctor.

The construction uses a small ringed site with structure and module sections in the same universe as the site, the stated sheafification and local-bijection hypotheses, additivity of the sheaf tensor in each variable, and existence of the tensor totals and derived category. The module docstring also announces the existence theorem for the derived tensor product; that theorem is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YU](https://stacks.math.columbia.edu/tag/06YU) | `canonicalDerivedTensorProduct` | the derived tensor product |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 6.2 | `canonicalDerivedTensorProduct` | X ⊗^L Y on a site |
| SGA | 4 XVII 4.1.7 | `canonicalDerivedTensorProduct` | (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExistenceOnARingedSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct_eq`, `Stacks.DerivedTensor.RingedSite.exists_derivedTensorProduct`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
