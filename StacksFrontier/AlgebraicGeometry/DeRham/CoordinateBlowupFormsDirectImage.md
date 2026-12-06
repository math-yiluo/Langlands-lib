# Zero-dimensional projective space over the integers

Module `StacksFrontier.AlgebraicGeometry.DeRham.CoordinateBlowupFormsDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isIso_terminalFrom_projectiveSpaceAtUniverse_of_zero` says that the map from zero-dimensional projective space over the integers to the terminal scheme is an isomorphism. Projective space in dimension zero is Proj of the polynomial ring in one variable, hence the spectrum of its coefficient ring. The chosen universe lift of the integers has terminal spectrum, and the identification with that spectrum intertwines the terminal maps by uniqueness. The file does not compute direct images of differential forms.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DeRham/CoordinateBlowupFormsDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 1 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
