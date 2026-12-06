# Tensor products with a geometrically normal algebra

Module `StacksFrontier.RingTheory.GeometricallyNormal.TensorProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct_of_isNormalRing` (Stacks 06DF): for a field `k`, a geometrically normal `k`-algebra `A` and a `k`-algebra `B` that is a normal ring, `A ⊗[k] B` is a normal ring. Neither algebra is assumed to be a domain, Noetherian or of finite type, and `k`, `A`, `B` lie in independent universes.

Since normality is local and localizations of `A` stay geometrically normal, the proof reduces to `A` and `B` normal domains. `B` is the directed union of finitely generated normal subalgebras (fields being Nagata), which reduces to `B` of finite type. Then `A ⊗[k] B` is the intersection of `Frac A ⊗[k] B` and `A ⊗[k] Frac B` inside `Frac A ⊗[k] Frac B`; the first is normal because `Frac A` is geometrically reduced over `k`, the second by geometric normality of `A`. Hence `A ⊗[k] B` is integrally closed, reduced with finitely many minimal primes, and so normal.

Other results:

- `Algebra.IsGeometricallyNormal.isGeometricallyReduced`: geometrically normal implies geometrically reduced.
- `Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct_of_field`: `L ⊗[k] A` is normal for a field extension `L/k` in any universe, through its finitely generated subextensions, which are small over `k` (`Algebra.EssFiniteType.small_of_field`).
- `TensorProduct.range_map_eq_inf_of_injective` and its algebra form: for `f` injective over a field, the range of `f ⊗ g` is the intersection of the ranges of `f ⊗ id` and `id ⊗ g`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06DF](https://stacks.math.columbia.edu/tag/06DF) | `Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct_of_isNormalRing` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.1.4 | `TensorProduct.range_map_eq_inf_of_injective` | special case |
| SGA | 3 VIB 11.8 | `TensorProduct.range_map_eq_inf_of_injective` | special case |
| EGA | 0 6.1.4 | `Algebra.TensorProduct.range_map_eq_inf_of_injective` | special case |
| EGA | 0 23.1.7 | `isNormalRing_tensorProduct_of_isGeometricallyReduced` | partial |
| EGA | IV 21.14.4 | `isNormalRing_tensorProduct_of_isGeometricallyReduced` | special case |
| EGA | IV 6.7.6 | `isNormalRing_tensorProduct_of_isGeometricallyReduced` | partial |
| EGA | IV 21.14.4 | `isNormalRing_tensorProduct_of_isDomain_of_finiteType` | special case |
| EGA | IV 21.14.4 | `isNormalRing_tensorProduct_of_isDomain` | special case |
| EGA | IV 21.14.4 | `Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct_of_isNormalRing` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyNormal/TensorProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 9 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
