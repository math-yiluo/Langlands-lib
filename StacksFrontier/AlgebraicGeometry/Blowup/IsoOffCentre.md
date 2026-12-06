# The blowup off its centre

Module `StacksFrontier.AlgebraicGeometry.Blowup.IsoOffCentre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal sheaf data `I` on a scheme `X`, the instance `isIso_blowUpToBase_restrict_compl_support` states that the blowup morphism `blowUpToBase I` restricts to an isomorphism over the open `I.support.compl`, the complement of the support of `I` (Tag 02OS, part (1)). It is the theorem `isIso_blowUp_restrict_compl_support` of the module `StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic`, which writes the complement out; there the result is proved on affine opens where `I` is the unit ideal and extended by locality on the target. As an instance it discharges hypotheses of the form `IsIso (blowUpToBase I ∣_ I.support.compl)` by synthesis.

The module docstring's account of the proof, through `Proj` of a polynomial ring and Tag 0G5W, describes constructions that are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 XVIII 2.1 | `isIso_blowUpToBase_restrict_compl_support` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/IsoOffCentre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 1 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
