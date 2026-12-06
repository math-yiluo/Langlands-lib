# Affine neighbourhoods of generic points of components

Module `StacksFrontier.AlgebraicGeometry.Properties.GenericPoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite family of distinct irreducible components of a quasi-separated scheme, `exists_pairwise_disjoint_affine_opens_of_generic_points` finds pairwise disjoint affine opens containing their respective generic points. First choose affine neighbourhoods avoiding the other selected components. Then shrink each around its generic point to avoid the quasi-compact union of the other chosen opens. The finite disjoint union is itself an affine open, giving a common affine neighbourhood (`exists_affine_open_containing_generic_points`).

`exists_affineOpen_mem_of_genericPoints_irreducibleComponents` strengthens the common-neighbourhood conclusion to include one further arbitrary point. Start with an affine neighbourhood of that point, and make the opens for generic points not yet contained in it disjoint from it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ZV](https://stacks.math.columbia.edu/tag/01ZV) | `exists_pairwise_disjoint_affine_opens_of_generic_points` | pairwise disjoint neighborhoods |
| [01ZV](https://stacks.math.columbia.edu/tag/01ZV) | `exists_affine_open_containing_generic_points` | common affine neighborhood |
| [01ZX](https://stacks.math.columbia.edu/tag/01ZX) | `exists_affineOpen_mem_of_genericPoints_irreducibleComponents` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/GenericPoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
