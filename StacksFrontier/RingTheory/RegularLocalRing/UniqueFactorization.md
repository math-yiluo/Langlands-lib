# Unique factorization in regular local rings

Module `StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves that principal localizations of a regular local ring have trivial Picard group and uses this to establish unique factorization in the original ring.

- `IsRegularLocalRing.pic_subsingleton_localization_away` says that `CommRing.Pic` of R localized at the powers of f is subsingleton for a commutative regular local ring R and any element f. Equivalently, every invertible module over the localization is free.
- `IsRegularLocalRing.stacks_uniqueFactorizationMonoid` proves unique factorization for any commutative regular local ring, using the fact that such a ring is a domain.

For the Picard result, an invertible module is obtained by localizing a finite R-module and its bounded finite free resolution. In K₀ of the localization, its class is the Euler characteristic of that resolution, and the determinant kills each free term and takes the class of the invertible module to its Picard class.

For the regular local theorem, the positive-dimensional induction step inverts a prime parameter x, applies the local criterion using regular local rings of smaller dimension and the Picard result, then returns to R by Nagata’s criterion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AFZ](https://stacks.math.columbia.edu/tag/0AFZ) | `pic_subsingleton_localization_away` |  |
| [0AG0](https://stacks.math.columbia.edu/tag/0AG0) | `stacks_uniqueFactorizationMonoid` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 21.7.6 | `exists_prime_parameter` | Affine integral case |
| EGA | IV 21.11.1 | `uniqueFactorizationMonoid_regularLocal_dim` |  |
| SGA | 2 XI 3.13 | `uniqueFactorizationMonoid_regularLocal_dim` |  |
| SGA | 6 X 7.8 | `uniqueFactorizationMonoid_regularLocal_dim` | partial |
| SGA | 7 VIII 6.5.1 | `uniqueFactorizationMonoid_regularLocal_dim` | special case |
| SGA | 2 XI 3.13 | `stacks_uniqueFactorizationMonoid` |  |
| SGA | 6 X 7.8 | `stacks_uniqueFactorizationMonoid` | more general |
| SGA | 7 VIII 6.5.1 | `stacks_uniqueFactorizationMonoid` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/RegularLocalRing/UniqueFactorization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 23 are kept. The 1 left out are not needed by the results for which the extract is made: `UniqueFactorizationMonoid.of_localization_maximal_of_pic_subsingleton`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `IsRegularLocalRing.uniqueFactorizationMonoid` is `IsRegularLocalRing.stacks_uniqueFactorizationMonoid` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
