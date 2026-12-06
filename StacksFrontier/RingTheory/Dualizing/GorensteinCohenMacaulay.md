# A Gorenstein local ring is Cohen–Macaulay

Module `StacksFrontier.RingTheory.Dualizing.GorensteinCohenMacaulay`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsGorensteinLocalRing.isCohenMacaulayLocalRing`: a Noetherian local ring that is Gorenstein is Cohen–Macaulay.

The regular module of a Gorenstein local ring, placed in degree zero, is a dualizing complex, so some shift `A[-m]` of it is a normalized dualizing complex. That shift is cohomologically concentrated in the single degree `m`, and the criterion characterizing Cohen–Macaulay rings by a normalized dualizing complex concentrated in one degree gives the result.

The module docstring also announces that Gorenstein rings are Cohen–Macaulay; that global statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/GorensteinCohenMacaulay.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Dualizing.IsGorensteinRing.isCohenMacaulayRing`, `Dualizing.isCohenMacaulayLocalRing_iff_propForm`, `Dualizing.localRingDepth_eq_depthSup`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
