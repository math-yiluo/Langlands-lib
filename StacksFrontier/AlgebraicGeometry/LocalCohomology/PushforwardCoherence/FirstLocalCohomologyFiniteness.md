# Transport of adic completion under ring isomorphisms

Module `StacksFrontier.AlgebraicGeometry.LocalCohomology.PushforwardCoherence.FirstLocalCohomologyFiniteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative-ring isomorphism `e : R ≃+* S` and an ideal I of R, `Stacks.LocalCohomology.adicCompletionRingEquivCongr` identifies the I-adic completion of R with the e(I)-adic completion of S. The induced isomorphisms R/Iⁿ ≃ S/e(I)ⁿ commute with the quotient transition maps, so applying them componentwise to compatible families gives inverse ring maps on completions. The module docstring describes the finiteness of the first local cohomology module `H¹_Z(M)`, its translation into a condition on completed local rings, and the identification of the reduced closure of a point of an affine scheme with the spectrum of a quotient; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LocalCohomology/PushforwardCoherence/FirstLocalCohomologyFiniteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 1 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
