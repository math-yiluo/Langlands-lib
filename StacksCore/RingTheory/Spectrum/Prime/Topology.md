# Preconnectedness of the prime spectrum

Module `StacksCore.RingTheory.Spectrum.Prime.Topology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative semiring `R`, `PrimeSpectrum.preconnectedSpace_iff_mul_eq_zero_add_eq_one` states that `Spec R` is preconnected exactly when each pair `e, f` with `ef = 0` and `e + f = 1` has `e = 0` or `f = 0`. The proof identifies clopens with basic opens from such pairs and uses that a nilpotent idempotent is zero.

Over a commutative ring, `PrimeSpectrum.preconnectedSpace_iff_isIdempotentElem` replaces the pair criterion by the condition that all idempotents are zero or one, using the complement `1 − e`. For a nonzero ring, `PrimeSpectrum.connectedSpace_iff_isIdempotentElem` gives the same criterion for connectedness because the spectrum is nonempty.

In a semiring an idempotent need not have a complement. The zero ring has empty spectrum, which is preconnected but not connected in Lean.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00EF](https://stacks.math.columbia.edu/tag/00EF) | `preconnectedSpace_iff_mul_eq_zero_add_eq_one` | for a semiring, phrased with complementary pairs |
| [00EF](https://stacks.math.columbia.edu/tag/00EF) | `preconnectedSpace_iff_isIdempotentElem` | without the nonzero hypothesis, for `PreconnectedSpace` |
| [00EF](https://stacks.math.columbia.edu/tag/00EF) | `connectedSpace_iff_isIdempotentElem` |  |
| [00DZ](https://stacks.math.columbia.edu/tag/00DZ) | `PrimeSpectrum.basicOpen` |  |
| [00E0](https://stacks.math.columbia.edu/tag/00E0) | `PrimeSpectrum.basicOpen_eq_zeroLocus_compl` | 11 |
| [00E0](https://stacks.math.columbia.edu/tag/00E0) | `PrimeSpectrum.basicOpen_eq_bot_iff` | 12 |
| [00E0](https://stacks.math.columbia.edu/tag/00E0) | `PrimeSpectrum.basicOpen_mul` | 15 |
| [00E1](https://stacks.math.columbia.edu/tag/00E1) | `PrimeSpectrum.zariskiTopology` |  |
| [00E2](https://stacks.math.columbia.edu/tag/00E2) | `PrimeSpectrum.comap` |  |
| [00E2](https://stacks.math.columbia.edu/tag/00E2) | `PrimeSpectrum.comap_basicOpen` |  |
| [00E3](https://stacks.math.columbia.edu/tag/00E3) | `PrimeSpectrum.localization_comap_isInducing` |  |
| [00E4](https://stacks.math.columbia.edu/tag/00E4) | `PrimeSpectrum.localization_away_isOpenEmbedding` |  |
| [00E5](https://stacks.math.columbia.edu/tag/00E5) | `PrimeSpectrum.isClosedEmbedding_comap_of_surjective` |  |
| [00E8](https://stacks.math.columbia.edu/tag/00E8) | `PrimeSpectrum.compactSpace` |  |
| [00ED](https://stacks.math.columbia.edu/tag/00ED) | `PrimeSpectrum.primeSpectrumProdHomeo` |  |
| [00ED](https://stacks.math.columbia.edu/tag/00ED) | `PrimeSpectrum.sigmaToPiHomeo` | for an arbitrary finite product |
| [04PM](https://stacks.math.columbia.edu/tag/04PM) | `PrimeSpectrum.instSpectralSpace` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/RingTheory/Spectrum/Prime/Topology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `PrimeSpectrum.basicOpen_eq_of_unit_mul`, `PrimeSpectrum.basicOpen_eq_top_iff_isUnit`, `PrimeSpectrum.exists_basicOpen_disjoint_zeroLocus`, `PrimeSpectrum.iUnion_basicOpen_eq_compl_zeroLocus`, `PrimeSpectrum.isClopen_zeroLocus_of_isIdempotentElem_of_fg`, `isLocalRing_iff_existsUnique_isClosed_singleton`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
