# Quasi-coherence and finite type on covered opens

Module `StacksFrontier.AlgebraicGeometry.SubmoduleRelativeLocality.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For opens `U i` of `X` with `⨆ i, U i = W`, `iSup_preimage_eq_top` says that their preimages cover the open subscheme `W`. `restrictPreimageIso` identifies the two iterated restrictions of a module `M` to the preimage of `U i` in `W`, by their equal composites into X. This comparison and locality on W yield `isQuasicoherent_restrict_of_cover` and `isFiniteType_restrict_of_cover`. `isQuasicoherent_restrictTo_of_cover` and `isFiniteType_restrictTo_of_cover` apply them to concrete submodules using their associated module sheaves.

If two submodules agree on sections on every open inside `U ∩ V`, `restrictTo_glue_pair_left` and `restrictTo_glue_pair_right` identify their glue on U and V with the respective pieces; `obj_glue_pair_of_le_left` gives the sectionwise form on the first open. `isQuasicoherent_glue_pair` and `isFiniteType_glue_pair` give the corresponding property on `U ∪ V` if it holds for the first piece on U and the second piece on V, by locality. They do not assert those properties on the rest of X.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SubmoduleRelativeLocality/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SubmoduleRelativeLocality.obj_glue_pair_of_le_right`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
