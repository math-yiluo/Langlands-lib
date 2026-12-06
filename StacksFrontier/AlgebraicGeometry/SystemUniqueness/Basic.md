# Affine transitions of systems of scheme-theoretic images

Module `StacksFrontier.AlgebraicGeometry.SystemUniqueness.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a good diagram G in a limit-Noetherian situation indexed by a nonempty directed preorder, `isClosedImmersion_stageMap_imageι` identifies each stage image inclusion as a closed immersion, and the corresponding instances give quasi-compactness, separatedness and affineness.

`isAffineHom_imageSystem_map` proves that the transitions between stage images are affine. Postcomposing such a transition with the target image inclusion gives the source image inclusion followed by the affine transition between the model base changes. This composite is affine, and the target inclusion is separated, so affineness descends to the transition by cancellation.

The module docstring announces the limit assertion of Tag 0CNQ and the eventual-uniqueness half of Tag 0CNR for maps of image systems; none of these results is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SystemUniqueness/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 5 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
