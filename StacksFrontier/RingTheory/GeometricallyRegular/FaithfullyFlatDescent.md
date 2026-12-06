# Faithfully flat descent of geometric regularity

Module `StacksFrontier.RingTheory.GeometricallyRegular.FaithfullyFlatDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.StacksIsGeometricallyRegular.of_faithfullyFlat` (also `Stacks.GeometricallyRegular.FlatDescent.solution`): let `k` be a field and `A → B` a faithfully flat map of commutative `k`-algebras, given as `Algebra A B` with `IsScalarTower k A B` and `Module.FaithfullyFlat A B`. If `B` is geometrically regular over `k`, so is `A`.

For a finitely generated extension `K/k`, the ring `(A ⊗[k] K) ⊗[A] B` is isomorphic to `K ⊗[k] B`, hence regular, and it is faithfully flat over `A ⊗[k] K`; regularity descends along faithfully flat maps (`IsRegularRing.stacks_of_faithfullyFlat`), so `K ⊗[k] A` is regular.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07NH](https://stacks.math.columbia.edu/tag/07NH) | `StacksIsGeometricallyRegular.of_faithfullyFlat` | The source's faithfully flat `k`-algebra map `A → B` is `Algebra A B` with `IsScalarTower k A B` and `Module.FaithfullyFlat A B`, the latter being `(algebraMap A B).FaithfullyFlat` by `RingHom.faithfullyFlat_algebraMap_iff`; geometric regularity is `Algebra.IsGeometricallyRegular` (Definition 0382), which already implies the Noetherianness the source assumes. Named after the sibling 07NG, `IsRegularRing.of_faithfullyFlat`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyRegular/FaithfullyFlatDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.IsGeometricallyRegular.of_faithfullyFlat` is `Algebra.StacksIsGeometricallyRegular.of_faithfullyFlat` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
