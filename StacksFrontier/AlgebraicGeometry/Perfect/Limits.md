# Data for descent along an inverse system

Module `StacksFrontier.AlgebraicGeometry.Perfect.Limits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DescentSituation` bundles an inverse system of schemes indexed by the opposite of a directed preorder, with affine transition morphisms and quasi-compact quasi-separated stages. It includes a chosen cone and a proof that the cone is limiting; the vertex and projections thus specify the limit used for descent. It also fixes an index `base`. These are the hypotheses of the situation, not a descent conclusion. The index universe `v` is not bounded, so a large index preorder is admitted, whose limit in `Scheme.{u}` need not be the limit of a directed set. The structure's docstring refers to a variant `AlgebraicGeometry.SmallDescentSituation` with `Small.{u} I`, which is not defined in this file or its imports.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09RD](https://stacks.math.columbia.edu/tag/09RD) | `AlgebraicGeometry.DescentSituation` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 IV 3.2 | `AlgebraicGeometry.DescentSituation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/Limits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
