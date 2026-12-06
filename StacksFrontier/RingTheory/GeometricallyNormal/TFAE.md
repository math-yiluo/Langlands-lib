# A field-extension criterion for geometric normality

Module `StacksFrontier.RingTheory.GeometricallyNormal.TFAE`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be a field of exponential characteristic p, A a commutative k-algebra and kᵖᵉʳᶠ a specified perfect closure. The theorem `Algebra.isNormalRing_tensorProduct_tfae` (Stacks 037Z) proves that normality of k′ ⊗ₖ A for every field extension is equivalent to testing every finitely generated extension, to testing every finite purely inseparable extension, and to testing only kᵖᵉʳᶠ. The first three quantifiers use extensions in the base field's universe; the perfect closure and A may have independent universes. Here normality means that every prime localization is an integrally closed domain.

The central reduction, `isNormalRing_tensorProduct_of_forall_fg_intermediateField`, writes `L ⊗[k] A` as the directed union of the subrings `F ⊗[k] A` for the finitely generated intermediate fields `F`, with normality preserved along directed unions. For each finitely generated extension, the proof passes to a larger field that is separably generated over a suitable finite purely inseparable extension of the base. Base change by a separably generated extension preserves normality by polynomial extension, localization and the finite separable step; normality descends along the faithfully flat extension used in the reduction. Finite purely inseparable extensions embed over k in the perfect closure, giving descent from the single perfect-closure test.

## Auxiliary results

`isNormalRing_of_directedUnion` treats monotone directed unions of normal subrings; `isNormalRing_mvPolynomial` handles arbitrarily many variables by finite-variable subrings. `IsNormalRing.of_etale` gives étale ascent. Its domain case embeds the étale algebra in its generic fibre, which is reduced and Artinian, and uses compatibility of integral closure with smooth base change. The general case reduces to localizations of the base at primes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [037Z](https://stacks.math.columbia.edu/tag/037Z) | `isNormalRing_tensorProduct_tfae` | The source's four conditions in its order, with a normal ring spelled by the library's `IsNormalRing` (Definition 00GV), a finitely generated field extension by `Algebra.EssFiniteType`, and the perfect closure taken abstractly, as `IsPerfectClosure`. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.5.3 | `IsNormalRing.of_etale_of_isDomain` | (vi), special case |
| EGA | IV 21.14.4 | `isNormalRing_tensorProduct_of_finiteDimensional` | special case |
| EGA | IV 4.3.5 | `isNormalRing_tensorProduct_of_finiteDimensional` | special case |
| EGA | IV 21.14.4 | `isNormalRing_tensorProduct_of_isSeparable` | special case |
| EGA | IV 4.3.5 | `isNormalRing_tensorProduct_of_isSeparable` | special case |
| EGA | IV 6.7.6 | `isNormalRing_tensorProduct_of_isSeparable` | special case |
| EGA | IV 21.14.4 | `isNormalRing_tensorProduct_of_isSeparablyGenerated` | special case |
| EGA | IV 4.3.5 | `isNormalRing_tensorProduct_of_isSeparablyGenerated` | special case |
| EGA | IV 21.14.4 | `isNormalRing_tensorProduct_of_isSeparablyGenerated_of_isScalarTower` | special case |
| EGA | IV 6.14.2 | `isNormalRing_tensorProduct_of_isSeparablyGenerated_of_isScalarTower` | special case |
| EGA | IV 6.7.7 | `isNormalRing_tensorProduct_of_forall_finiteDimensional_isPurelyInseparable` | (b) ⇒ (c), (b) ⇒ (d) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyNormal/TFAE.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 11 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
