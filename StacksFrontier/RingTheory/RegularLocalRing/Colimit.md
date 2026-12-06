# Quotienting a regular local ring by a parameter

Module `StacksFrontier.RingTheory.RegularLocalRing.Colimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton`: in a regular local ring A, an element x of the maximal ideal outside its square gives a regular local quotient A/(x). Since A is a domain and x is nonzero, x is a nonzerodivisor; locality and nontriviality hold for the quotient because x belongs to the maximal ideal. Quotienting by x lowers the dimension by one and the minimal number of generators of the maximal ideal by at least one, which gives regularity. The module docstring announces that a Noetherian directed colimit of regular local rings is regular; that theorem is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/RegularLocalRing/Colimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 4 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
