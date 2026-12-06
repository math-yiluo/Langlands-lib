# The minimal number of affine opens covering an open subscheme

Module `StacksFrontier.AlgebraicGeometry.Cohomology.AffineCoverVanishing.CoveringNumber`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The number `minimalAffineCoverCardinality U` is the infimum of the sizes of finite covers of U by affine opens of X; by convention it is zero when no such cover exists. `exists_fin_affine_cover_of_isCompact` uses the affine-open basis and quasi-compactness to find a finite subcover indexed by Fin n. Therefore `exists_affine_cover_card_eq` proves that the infimum is attained when U is quasi-compact. Without quasi-compactness the definition alone gives no such cover. The module docstring also announces the value at the empty open and a comparison with the covering number computed in the open subscheme; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XI](https://stacks.math.columbia.edu/tag/01XI) | `AlgebraicGeometry.minimalAffineCoverCardinality` | affine covering number |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoverVanishing/CoveringNumber.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.minimalAffineCoverCardinality_bot`, `AlgebraicGeometry.minimalAffineCoverCardinality_top_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
