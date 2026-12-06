# Geometric regularity and extensions of the base field

Module `StacksFrontier.RingTheory.GeometricallyRegular.BaseFieldExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Geometric regularity is this library's `Algebra.StacksIsGeometricallyRegular`.

- `Algebra.isGeometricallyRegular_iff_tower_top_of_isSeparable`: for a separable algebraic field extension `k'/k` (`Algebra.IsSeparable k k'`, not necessarily finite) and a `k'`-algebra `A` viewed over `k` through `IsScalarTower k k' A`, `A` is geometrically regular over `k` if and only if it is over `k'`.
- `Stacks.GeometricallyRegular.SeparableBase.isRegularRing_tensorProduct`: if `A` is geometrically regular over `k`, then `R ⊗[k] A` is a regular ring for every essentially finite type `k`-algebra `R` that is a field, in any universe.
- `Stacks.GeometricallyRegular.SeparableBase.isGeometricallyRegular_tensorProduct`: for a finitely generated field extension `k'/k`, `k' ⊗[k] A` is geometrically regular over `k'`.
- `Stacks.FormalFibres.exists_tensorProduct_ringEquiv` and `Stacks.FormalFibres.exists_fiber_ringEquiv`: compatible ring isomorphisms induce isomorphisms of tensor products and of fibres at corresponding primes.

For the forward direction, a finite separable intermediate field `F` is étale over `k`; then `F ⊗[k] A` is geometrically regular over `F` and `A` is étale over it, so `A` is geometrically regular over `F`, and `k'` is the directed union of such `F`. For the converse it suffices, by the purely inseparable criterion, that `L ⊗[k] A ≅ (k' ⊗[k] L) ⊗[k'] A` is regular for finite purely inseparable `L/k`; here `k' ⊗[k] L` is a field.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07QH](https://stacks.math.columbia.edu/tag/07QH) | `isGeometricallyRegular_iff_tower_top_of_isSeparable` | The source's separable algebraic extension `k'/k` is `Algebra.IsSeparable k k'`, which already contains algebraicity (`Algebra.IsSeparable.isAlgebraic`); no finiteness is assumed, the reduction to the finite case being internal to the proof (Lemma 07QG). `A` being an algebra over `k'` and over `k` at once is `IsScalarTower k k' A`, which pins the `k`-structure to be the restriction of the `k'`-structure. Geometric regularity is `Algebra.IsGeometricallyRegular` (Definition 0382), which already implies the Noetherianness Definition 0382 assumes. Named after Mathlib's `Algebra.isSeparable_tower_top_of_isSeparable`, `tower_top` naming the right-hand side. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.7.4.1 | `isField_tensorProduct` | special case |
| EGA | IV 6.7.6 | `isField_tensorProduct` | special case |
| SGA | 1 XIII 2.0.2 | `isField_tensorProduct` | special case |
| EGA | 0 22.5.8 | `isRegularRing_tensorProduct` | b) ⇒ b') |
| EGA | IV 6.7.6 | `isGeometricallyRegular_of_tower_top` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyRegular/BaseFieldExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
