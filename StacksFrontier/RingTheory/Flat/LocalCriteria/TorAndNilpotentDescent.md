# Flatness of a reduction over a localized ring

Module `StacksFrontier.RingTheory.Flat.LocalCriteria.TorAndNilpotentDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a localization of `R` at a submonoid `T`, let `I` be an ideal of `R`, and let `N` be an `A`-module with compatible `R`-action. `Stacks.Flatness.flat_quotient_map_of_isLocalization` transports flatness of `N/IN` over `R/I` to flatness of `N/(IA)N` over `A/IA`. The proof notes that `A/IA` is the localization of `R/I` at the image of `T`, reduces flatness over it to flatness over `R/I`, and identifies the two quotient modules after restriction of scalars.

The module docstrings also announce Tor vanishing against finite length modules (Tag 00MJ), the criterion of Tag 0H7N and nilpotent descent of flatness (Tag 051J); the file does not hold them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/LocalCriteria/TorAndNilpotentDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 1 are kept. The 32 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 5 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
