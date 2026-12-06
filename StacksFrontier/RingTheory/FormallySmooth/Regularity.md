# Regularity and adic formal smoothness of local maps

Module `StacksFrontier.RingTheory.FormallySmooth.Regularity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : A →+* B` be a local homomorphism of Noetherian local rings, viewed as an algebra, with residue field `k` of `A` and special fibre `Bbar = k ⊗[A] B`. Both public theorems state `List.TFAE` of four conditions: `IsRegularRingHom f`; `Module.Flat A B` together with `Algebra.StacksIsGeometricallyRegular k Bbar`; flatness together with `RingHom.FormallySmoothNAdic` of `k → Bbar` for the maximal ideal of `Bbar`; and `RingHom.FormallySmoothNAdic f (maximalIdeal B)`. Formal smoothness is taken in universe `max u v`.

`isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae` assumes that `A` and `B` are complete for their maximal ideals. Conditions 2, 3 and 4 are equivalent by `flat_geometricallyRegular_specialFiber_formallySmooth_tfae` from `GeometricallyRegular.FormalSmoothness`; regularity gives condition 2 from the fibre over the closed point. For 4 ⇒ 1, the fibre over a prime `p` of `A` is handled by base change to `A ⧸ p`: a reduction to a Cohen subring and derivations that detect coefficients which are not `q`-th powers, for `q` the characteristic exponent, show that the generic fibre of a formally smooth map of complete local domains is geometrically regular.

`isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae_0h7u` drops completeness and instead assumes that the map from `A` to its maximal-ideal-adic completion is regular. For 4 ⇒ 1 it passes to the completions, applies the complete case, and descends regularity along the faithfully flat completion map of `B`.

The module docstring also lists `exists_derivation_extension_of_formallySmoothNAdic`; this file holds only the private variant `exists_derivation_extension_of_formallySmoothNAdic'`, for a complete target ideal.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07PM](https://stacks.math.columbia.edu/tag/07PM) | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae` |  |
| [0H7U](https://stacks.math.columbia.edu/tag/0H7U) | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae_0h7u` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 7.7 | `isRegularLocalRing_of_flat_geometricallyRegular_specialFiber` | special case |
| EGA | IV 7.5.4 | `isGeometricallyRegular_genericFiber_of_completeLocal` | partial |
| EGA | 0 19.7.1 | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae` | complete case |
| EGA | 0 19.0.2 | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae` | I, complete case |
| EGA | IV 7.5.4 | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae` | (i) |
| SGA | 1 III 1.7 | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae` | Noetherian complete case |
| EGA | IV 7.5.3 | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae` | (iv), special case |
| SGA | 1 III 1.3 | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae` | special case |
| EGA | 0 19.0.2 | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae_0h7u` | I, A→A^∧ regular |
| EGA | 0 19.7.1 | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae_0h7u` | A → A^ regular |
| EGA | IV 7.5.4 | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae_0h7u` | (i) |
| EGA | IV 7.5.3 | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae_0h7u` | (iv), special case |
| SGA | 1 III 1.3 | `isRegularRingHom_flat_geometricallyRegular_specialFiber_formallySmooth_tfae_0h7u` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FormallySmooth/Regularity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 40 declarations of the source file 36 are kept. The 4 left out are not needed by the results for which the extract is made: `exists_derivation_extension_of_formallySmoothNAdic`, `exists_derivation_extension_tensorProduct`, `isGeometricallyRegular_genericFiber_of_perfectField`, `isRegularRing_quotient_polynomial_sub_C_of_not_pow_fractionRing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 13 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
