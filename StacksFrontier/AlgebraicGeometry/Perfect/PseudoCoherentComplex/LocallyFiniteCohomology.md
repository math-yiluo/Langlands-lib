# Coherence and locally finite cohomological support of perfect objects

Module `StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentComplex.LocallyFiniteCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All declarations are in the namespace `Stacks.AlgebraicGeometry.PerfectCohomology`. Let `X` be a scheme and `K` a perfect object of `D(𝒪_X)` (`RingedSpace.IsPerfect K`). If `X` is locally Noetherian, `isCoherent_homology` proves the cohomology sheaf `Hⁿ(K)` coherent for each `n`. Choose a representing complex and local strictly perfect models. `isCoherent_restrict_of_strictModel` uses a quasi-isomorphism from such a model to the restricted representative to identify their cohomology, and the model has coherent cohomology by closure of coherence under homology. Coherence then follows from the open-cover criterion `isCoherent_of_cover_restrict`.

`locally_finite_homology` needs no local Noetherianity: around each point, a strictly perfect model is bounded, so only finitely many `n` have `Hⁿ(K)` with support meeting that neighbourhood. The resulting bound is local, not a uniform bound for an arbitrary `X`. The module docstring also lists a result on ranks of finite locally free cohomology modules, which the file does not contain.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FEP](https://stacks.math.columbia.edu/tag/0FEP) | `isCoherent_homology` | locally_finite_cohomology |
| [0FEP](https://stacks.math.columbia.edu/tag/0FEP) | `locally_finite_homology` | locally_finite_cohomology |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentComplex/LocallyFiniteCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.PerfectCohomology.exists_finset_finiteLocallyFreeRank_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
