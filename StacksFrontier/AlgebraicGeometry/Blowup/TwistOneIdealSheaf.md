# Gluing local isomorphisms of sheaves of modules

Module `StacksFrontier.AlgebraicGeometry.Blowup.TwistOneIdealSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.SheafOfModules.OModuleLocalPresheaf.LocalEquiv.gluedIso` turns a compatible family of local linear equivalences for two sheaves of modules into an isomorphism of sheaves. The `LocalEquiv` datum covers the whole space and supplies comparisons on subopens with compatibility under restriction and agreement on overlaps.

For each open the local data glue to a linear equivalence by the sheaf condition. These equivalences are natural in the open, so they give an isomorphism of the module presheaves. The fully faithful forgetful functor lifts it to an isomorphism of the original module sheaves.

The module docstring also announces the affine case of part (3) of Tag 02OS (`𝒪(1)` on `Proj (⨁ₙ Iⁿ)` is the exceptional ideal sheaf), together with its chartwise ingredients; those are not in this file. The general statement is `AlgebraicGeometry.twistOneIsoExceptionalIdealModule` in `StacksFrontier.AlgebraicGeometry.Blowup.TwistOneExceptionalIdeal`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/TwistOneIdealSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 1 are kept. The 29 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
