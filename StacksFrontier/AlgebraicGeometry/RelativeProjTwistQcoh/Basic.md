# Affine-base preimages in relative Proj

Module `StacksFrontier.AlgebraicGeometry.RelativeProjTwistQcoh.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a sheaf graded algebra on S in the sense of `SheafGradedAlgebra`, and `P = Proj_S(A)`. For an affine open `U ⊆ S`, the chart's open range is the preimage of U (`Stacks.AlgebraicGeometry.RelativeProjTwistQcoh.opensRange_chart`). `chartIsoPreimage` identifies that preimage with the absolute Proj of A's graded ring of sections over U. It uses the identification of an open immersion's source with its image; `chartIsoPreimage_hom_comp` states that following the isomorphism by the chart equals the inclusion into P. The module docstring, title included, announces that quasi-coherence of the homogeneous pieces of a graded algebra on a relative Proj follows from chart identifications; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjTwistQcoh/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjTwistQcoh.isQuasicoherent_piece`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
