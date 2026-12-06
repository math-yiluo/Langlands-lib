# An affine scheme as a limit of affine stages

Module `StacksFrontier.AlgebraicGeometry.AffineStageDescent.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine scheme S, `affineStageCone` has vertex S over the inverse diagram of spectra of the finitely generated subalgebras of Γ(S,𝒪_S). It transports the cone for the spectrum of this ring across the canonical isomorphism S ≅ Spec Γ(S,𝒪_S). `isLimit_affineStageCone` transports the limit property along the same cone isomorphism. The file constructs only this limit presentation: the descent of finitely presented modules and schemes to a stage, which the module docstring announces, is not in it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineStageDescent/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_finitePresentation_baseChange_of_isAffine`, `AlgebraicGeometry.exists_finitePresentation_baseChange_specAdjoinFinsetDiagram`, `AlgebraicGeometry.exists_isFinitePresentation_pullback_of_isAffine`, `AlgebraicGeometry.exists_isFinitePresentation_pullback_specAdjoinFinsetDiagram`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
