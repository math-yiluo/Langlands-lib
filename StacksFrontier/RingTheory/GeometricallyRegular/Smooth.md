# Smooth ascent of geometric regularity

Module `StacksFrontier.RingTheory.GeometricallyRegular.Smooth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.StacksIsGeometricallyRegular.of_smooth` (also `Stacks.GeometricallyRegular.SmoothAscent.solution`): let `k` be a field and `A → B` a smooth map of commutative `k`-algebras, given as `Algebra A B` with `IsScalarTower k A B` and `Algebra.Smooth A B`. If `A` is geometrically regular over `k`, so is `B`.

For a finitely generated field extension `K/k`, the ring `K ⊗[k] B` is isomorphic to `(A ⊗[k] K) ⊗[A] B`, which is smooth over the regular ring `A ⊗[k] K`; regularity ascends along smooth maps (`Algebra.stacks_isRegularRing_of_smooth`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07QF](https://stacks.math.columbia.edu/tag/07QF) | `StacksIsGeometricallyRegular.of_smooth` | The source's smooth `k`-algebra map `A → B` is `Algebra A B` with `IsScalarTower k A B` and `Algebra.Smooth A B`, the latter being `(algebraMap A B).Smooth` by `RingHom.smooth_algebraMap` and being Definition 00T2; geometric regularity is `Algebra.IsGeometricallyRegular` (Definition 0382), which already implies the Noetherianness Definition 0382 assumes. Named after the sibling 07NH, `IsGeometricallyRegular.of_faithfullyFlat`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyRegular/Smooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.GeometricallyRegular.SmoothAscent.baseChangeCompAlgEquiv_tmul_tmul`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.IsGeometricallyRegular.of_smooth` is `Algebra.StacksIsGeometricallyRegular.of_smooth` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
