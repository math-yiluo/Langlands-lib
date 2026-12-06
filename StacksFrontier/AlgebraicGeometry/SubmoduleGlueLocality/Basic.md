# Restricting a glued submodule to one of its pieces

Module `StacksFrontier.AlgebraicGeometry.SubmoduleGlueLocality.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F` be an `𝒪_X`-module, `W i` a family of opens, and `N i` submodules of `F` that agree in the sense of `Agree W N` (the same sections over every open inside two members of the family). Then the restriction of their glue `glue W N` to `W j` is the restriction of `N j` there (`Stacks.AlgebraicGeometry.SubmoduleGlueLocality.restrictTo_glue_of_le`). The proof compares sections over each open `V` of `W j`: its image in `X` lies in `W j`, so the glueing identity `glue_obj_of_le` applies there. The family need not cover `X`.

The module docstring also announces the locality of quasi-coherence over a cover and the transfer of quasi-coherence, finite type and coherence from the pieces to the glue; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SubmoduleGlueLocality/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SubmoduleGlueLocality.isCoherent_glue`, `Stacks.AlgebraicGeometry.SubmoduleGlueLocality.isFiniteType_glue`, `Stacks.AlgebraicGeometry.SubmoduleGlueLocality.isQuasicoherent_glue`, `Stacks.AlgebraicGeometry.SubmoduleGlueLocality.isQuasicoherent_toSheafOfModules_of_restrict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
