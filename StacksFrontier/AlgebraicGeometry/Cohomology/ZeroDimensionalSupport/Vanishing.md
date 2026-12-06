# Higher-cohomology vanishing for zero-dimensional support

Module `StacksFrontier.AlgebraicGeometry.Cohomology.ZeroDimensionalSupport.Vanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Spec k` be proper over a field `k` and `F` a coherent module on `X` whose support `SheafOfModules.supp F` has topological Krull dimension at most zero. `isAffine_subscheme_annihilatorIdeal_of_topologicalKrullDim_supp_le_zero` proves that the closed subscheme `Z` cut out by the annihilator ideal `annihilatorIdeal F` is affine, taking local Noetherianity of `X` as an explicit hypothesis. The range of `Z ⟶ X` is the support of `F`, hence `Z` is at most zero-dimensional. Its proper map to `Spec k` is therefore finite (`isFinite_of_isProper_of_topologicalKrullDim_le_zero`), hence affine.

`isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero` (Tag 0AYT, clause (3)) proves that the `k`-vector space `Hⁱ(X, F) = cohomologyOverField k f F i` is zero for `i > 0`. Properness gives local Noetherianity of `X`. Write `F` as the direct image of a coherent `G` on `Z`, use vanishing of positive-degree cohomology of the quasi-coherent `G` on the affine scheme `Z`, and transport cohomology along the closed immersion. The dimension hypothesis concerns the support of `F`, not all of `X`.

The module docstring also announces clause (2), the decomposition of global sections as the direct sum of the stalks along the support, and clause (4), the Euler characteristic as the dimension of `H⁰`; none of them is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AYT](https://stacks.math.columbia.edu/tag/0AYT) | `isZero_cohomologyOverField_of_topologicalKrullDim_supp_le_zero` | (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/ZeroDimensionalSupport/Vanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 2 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
