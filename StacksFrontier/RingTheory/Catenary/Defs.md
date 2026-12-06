# Order and topological formulations of catenarity

Module `StacksFrontier.RingTheory.Catenary.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Catenary.IsCatenaryOrder P` says that for every x ≤ y in a partial order P the lengths of strictly increasing chains (`LTSeries`) from x to y are bounded, and all chains from x to y whose steps are covering pairs ⋖ have the same length. `Catenary.IsCatenaryRing R` is this condition for `PrimeSpectrum R` ordered by inclusion.

`Catenary.isCatenaryOrder_of_orderIso` transports catenarity along an order isomorphism, and `Catenary.isCatenaryOrder_orderDual_iff` says that P is catenary exactly when its order dual is, by reversing chains. `Catenary.isCatenaryRing_iff_isCatenarySpace_primeSpectrum`: R is catenary exactly when the poset of irreducible closed subsets of its spectrum is a catenary order; the proof combines both facts with the order-reversing correspondence between primes and their closures.

`StacksIsUniversallyCatenary R` says that every finite-type R-algebra in the universe of R has catenary prime spectrum, in the topological sense `IrreducibleClosedsCodim.IsCatenarySpace`. It puts no Noetherian condition on R and is only the finite-type clause of Stacks Definition 00NL.

The module docstring also lists a structure of prime chains, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02IH](https://stacks.math.columbia.edu/tag/02IH) | `isCatenaryRing_iff_isCatenarySpace_primeSpectrum` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.1.4 | `IsCatenaryRing` |  |
| EGA | 0 16.1.4 | `isCatenaryRing_iff_isCatenarySpace_primeSpectrum` |  |
| EGA | IV 5.1.1 | `isCatenaryRing_iff_isCatenarySpace_primeSpectrum` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Catenary/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 7 are kept. The 9 left out are not needed by the results for which the extract is made: `Catenary.codim_lt_top_iff_bddChains`, `PrimeChain`, `PrimeChain.IsMaximal`, `PrimeChain.ctorIdx`, `PrimeChain.head_eq`, `PrimeChain.last_eq`, `PrimeChain.length`, `PrimeChain.mk`, `PrimeChain.series`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `IsUniversallyCatenary` is `StacksIsUniversallyCatenary` here.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
