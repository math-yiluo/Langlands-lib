# Descending morphisms between finitely presented schemes

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Relative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an essentially small cofiltered diagram of quasi-compact quasi-separated schemes with affine transitions and a limiting cone, let X and Y be finitely presented over a stage S_i, in the sense of the library's own predicate `FinitePresentation` (local finite presentation, quasi-compactness and quasi-separatedness) on their structure morphisms. `AlgebraicGeometry.exists_morphism_after_baseChange` gives a model at a later stage for every morphism between their pullbacks to the limit. Regard the map as a map from the limit of the base-changed source system into Y, descend it by local finite presentation, and use the pullback property to obtain the map over the later stage. The comparisons of the two pullbacks to the limit are characterized by the projections to X and Y (`overPullbackCompIso` and `iso_eq_overPullbackCompIso`). `eventually_eq_of_baseChange_eq` descends an equality of two maps at S_i that agree over the limit, using the eventual equality criterion for maps into a locally finite-type target and the pullback universal property.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ZM](https://stacks.math.columbia.edu/tag/01ZM) | `exists_morphism_after_baseChange` | part (2) |
| [01ZM](https://stacks.math.columbia.edu/tag/01ZM) | `eventually_eq_of_baseChange_eq` | part (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Relative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
