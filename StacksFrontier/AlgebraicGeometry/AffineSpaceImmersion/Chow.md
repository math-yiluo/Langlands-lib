# Chow modification from affine projective charts

Module `StacksFrontier.AlgebraicGeometry.AffineSpaceImmersion.Chow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any base scheme S, `hasAffineProjectiveChart` gives an immersion of each affine scheme locally of finite type over S into a projective space over S, using the immersion theorem for quasi-affine sources. If S is Noetherian, f : X → S is separated, locally of finite type and quasi-compact, and `HasSegreEmbedding S` is supplied, `hasDenseChowModification_of_hasSegreEmbedding` gives a proper surjective modification admitting an immersion into a projective space over S and isomorphic to X over a dense open of X. The theorem combines the affine charts with the assumed Segre construction. The module docstring also lists a variant without the dense open; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineSpaceImmersion/Chow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.hasChowModification_of_hasSegreEmbedding`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
