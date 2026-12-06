# Perfect objects have bounded coherent cohomology on Noetherian schemes

Module `StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentComplex.PerfectBoundedCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian scheme `X` and a perfect object `K` of `D(𝒪_X)` (`RingedSpace.IsPerfect K`), `Stacks.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect` proves that `K` lies in `DerivedCategoryB.derivedCategoryBBounded` for coherence: its cohomology sheaves are coherent and vanish outside finitely many degrees. Coherence holds degreewise by `isCoherent_homology` (Stacks Tag 0FEP). The local finiteness of cohomological support, `locally_finite_homology`, supplies an open cover on each member of which only finitely many degrees can have a nonzero stalk. By quasi-compactness choose a finite subcover and take the union of the finite degree sets; outside this union all stalks vanish, hence the cohomology sheaf is zero.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FXU](https://stacks.math.columbia.edu/tag/0FXU) | `isBoundedCoherent_of_isPerfect` | perfect_bounded_coherent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentComplex/PerfectBoundedCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
