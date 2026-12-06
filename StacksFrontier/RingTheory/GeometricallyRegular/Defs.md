# Geometric regularity over a field

Module `StacksFrontier.RingTheory.GeometricallyRegular.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field `k` and a commutative `k`-algebra `R`, the class `Algebra.StacksIsGeometricallyRegular k R` asserts that `K ⊗[k] R` is a regular ring (Mathlib's `IsRegularRing`) for every finitely generated field extension `K/k` with `K` in the universe of `k`. Its field `Algebra.StacksIsGeometricallyRegular.isRegularRing_tensorProduct` is registered as an instance; its constructor is `Algebra.StacksIsGeometricallyRegular.mk`. "Finitely generated" is `Algebra.EssFiniteType k K`, not finite dimension. Regularity includes Noetherianness, so taking `K = k` makes `R` Noetherian without a separate hypothesis.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0382](https://stacks.math.columbia.edu/tag/0382) | `StacksIsGeometricallyRegular` | Stated as condition (1) of Lemma 0381; condition (2) follows by instance resolution and the converse is that lemma. Regular ring is Definition 00OD, that is Mathlib's `IsRegularRing`, which already contains Noetherianness, so the source's hypothesis that `R` be Noetherian is not assumed but implied (take `K := k`). A finitely generated field extension is `Algebra.EssFiniteType` (`IntermediateField.essFiniteType_iff`), and the test field ranges over the universe of `k`, which is the source's condition for extensions in every universe. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.7.6 | `StacksIsGeometricallyRegular` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyRegular/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.IsGeometricallyRegular` is `Algebra.StacksIsGeometricallyRegular` here; `Algebra.IsGeometricallyRegular.isRegularRing_tensorProduct` is `Algebra.StacksIsGeometricallyRegular.isRegularRing_tensorProduct` here; `Algebra.IsGeometricallyRegular.mk` is `Algebra.StacksIsGeometricallyRegular.mk` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
