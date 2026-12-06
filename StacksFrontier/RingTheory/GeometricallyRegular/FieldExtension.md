# Testing geometric regularity by finite purely inseparable extensions

Module `StacksFrontier.RingTheory.GeometricallyRegular.FieldExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative algebra `A` over a field `k`, `Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable` shows that `K ⊗[k] A` is a regular ring for every finitely generated field extension `K/k` (`Algebra.EssFiniteType k K`) if and only if `k' ⊗[k] A` is regular for every finite purely inseparable extension `k'/k`. The extension fields on both sides range over one universe, independent of that of `k`. There is no separate Noetherian hypothesis on `A`. The direct implication holds because a finite extension is finitely generated. Conversely, a finitely generated `K` embeds, over a finite purely inseparable extension `k'` of `k`, into a field `K'` separable and finitely generated over `k'`; `K'` is a localization of a smooth `k'`-algebra, so regularity ascends from `k' ⊗[k] A` to `K' ⊗[k] A`, and faithfully flat descent along `K ⊗[k] A → K' ⊗[k] A` gives regularity of `K ⊗[k] A`.

`IsRegularRing.stacks_of_isLocalization` proves that an arbitrary localization of a regular ring is regular by comparing prime local rings. `Algebra.stacks_isRegularRing_tensorProduct_of_isGeometricallyRegular` gives regularity of `K ⊗[k] R` for a geometrically regular `R` and a finitely generated field extension `K/k` in any universe: the finite purely inseparable tests embed into the algebraic closure of `k` and are transported back by isomorphism. See also Stacks [07NF](https://stacks.math.columbia.edu/tag/07NF) and [07NG](https://stacks.math.columbia.edu/tag/07NG).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0381](https://stacks.math.columbia.edu/tag/0381) | `forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable` | Regular ring is Definition 00OD, that is Mathlib's `IsRegularRing`, which already contains Noetherianness; a finitely generated field extension is `Algebra.EssFiniteType` (`IntermediateField.fg_top_iff`) and a finite purely inseparable one is `Module.Finite` together with `IsPurelyInseparable`. The source's hypothesis that `A` be Noetherian is not assumed: it is implied by either side, since `A ≃ₐ[k] k ⊗[k] A`. The extension fields range over a single free universe, `w := u` giving the source's statement in full. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 19.6.5 | `isRegularRing_tensorProduct_of_smooth_of_isLocalization` | special case |
| EGA | 0 22.6.7 | `isRegularRing_tensorProduct_of_smooth_of_isLocalization` | special case |
| EGA | IV 17.15.1 | `isRegularRing_tensorProduct_of_smooth_of_isLocalization` | necessity |
| EGA | IV 6.7.4.1 | `isRegularRing_tensorProduct_of_smooth_of_isLocalization` | special case |
| EGA | IV 7.5.3 | `isRegularRing_tensorProduct_of_smooth_of_isLocalization` | (iv), special case |
| SGA | 3 XI 1.2 | `isRegularRing_tensorProduct_of_smooth_of_isLocalization` | (i) |
| EGA | IV 4.3.5 | `isRegularRing_tensorProduct_of_isSeparableExtension` | special case |
| EGA | IV 6.7.4.1 | `isRegularRing_tensorProduct_of_isSeparableExtension` | special case |
| EGA | 0 22.5.8 | `forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable` | b) ⇔ b') |
| EGA | IV 6.7.7 | `forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable` | (b) ⇔ (c), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyRegular/FieldExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.GeometricallyRegular.Criterion.solution`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.isRegularRing_tensorProduct_of_isGeometricallyRegular` is `Algebra.stacks_isRegularRing_tensorProduct_of_isGeometricallyRegular` here; `IsRegularRing.of_isLocalization` is `IsRegularRing.stacks_of_isLocalization` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 10 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
