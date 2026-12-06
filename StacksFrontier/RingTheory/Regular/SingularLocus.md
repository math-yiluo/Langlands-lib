# Regular loci and the J-0, J-1 and J-2 conditions

Module `StacksFrontier.RingTheory.Regular.SingularLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The regular locus of a commutative ring consists of the primes with regular local rings. J-0 requires a nonempty open contained in that locus; J-1 requires the locus itself to be open; J-2 asks that every finite-type algebra in the stated universe be J-1. For a Noetherian ring the J-1 criterion tests for a nonempty relatively open part of the regular locus in each prime closure whose generic point is regular. In particular it suffices that all prime quotients be J-0.

The J-0 lemmas descend along an injective finite-type map of domains from a Noetherian source (`isJ0_of_injective_finiteType`) and along principal localization (`isJ0_of_isLocalizationAway`). They also give ascent for an injective finite-type map of domains from a Noetherian J-0 source when the induced fraction-field extension is separable in the sense of `Algebra.StacksIsSeparableExtension` (`isJ0_of_finiteType_injective_of_isSeparable_fractionRing`). A nontrivial regular ring is J-0 (`isJ0_of_isRegularRing`), and a Noetherian J-0 domain has a nonzero principal localization that is regular (`exists_regular_localizationAway`). `Algebra.exists_finite_subalgebra_isFractionRing` gives, for a finite extension `L` of the fraction field of a domain `A`, a finite `A`-subalgebra of `L` with fraction field `L`.

For a Noetherian base, `isJ2_tfae` gives four equivalent conditions: J-2; J-0 for every finite-type domain algebra; J-1 for every finite algebra; and existence, in each finite purely inseparable extension of a prime residue field, of a finite J-0 subalgebra over the base having that extension as fraction field. The last condition includes both finiteness over the original ring and the fraction-field condition.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07P7](https://stacks.math.columbia.edu/tag/07P7) | `IsJ0` | (1) |
| [07P7](https://stacks.math.columbia.edu/tag/07P7) | `StacksIsJ1` | (2) |
| [07P7](https://stacks.math.columbia.edu/tag/07P7) | `StacksIsJ2` | (3) |
| [07P8](https://stacks.math.columbia.edu/tag/07P8) | `isJ1_iff_zeroLocus_inter_regularLocus_contains_nonempty_open` |  |
| [07P9](https://stacks.math.columbia.edu/tag/07P9) | `isJ1_of_forall_quotient_isJ0` |  |
| [07PA](https://stacks.math.columbia.edu/tag/07PA) | `isJ0_of_injective_finiteType` |  |
| [07PB](https://stacks.math.columbia.edu/tag/07PB) | `isJ0_of_finiteType_injective_of_isSeparable_fractionRing` |  |
| [07PC](https://stacks.math.columbia.edu/tag/07PC) | `isJ2_tfae` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.12.4.1 | `isJ0_of_finiteType_injective_of_isSeparable_fractionRing` |  |
| EGA | IV 12.1.1.3 | `Algebra.exists_finite_subalgebra_isFractionRing` | partial |
| EGA | IV 6.12.4 | `isJ2_tfae` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Regular/SingularLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `IsJ1` is `StacksIsJ1` here; `IsJ2` is `StacksIsJ2` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
