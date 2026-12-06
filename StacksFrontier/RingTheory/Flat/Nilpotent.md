# Flatness of a flat algebra modulo an extended ideal

Module `StacksFrontier.RingTheory.Flat.Nilpotent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat algebra `S` over `R` and any ideal `I` of `R`, `flat_quotient_map` proves that `S/IS` is flat over `R/I`, with the `R/I`-algebra structure induced by `R → S`. The proof identifies `S/IS` with the base change `(R/I) ⊗[R] S`; no nilpotence assumption on `I` is required.

The module docstrings also announce lifting of bases across nilpotent ideals, a local criterion over a local ring with nilpotent maximal ideal and further quotient results; the file does not hold them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/Nilpotent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 1 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 11 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
