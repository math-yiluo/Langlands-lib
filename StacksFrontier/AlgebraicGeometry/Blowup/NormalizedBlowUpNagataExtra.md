# Normalization of a blowup that is already normal

Module `StacksFrontier.AlgebraicGeometry.Blowup.NormalizedBlowUpNagataExtra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `x` be a point of a scheme `X` with closed singleton, and assume every quasi-compact open of `X` has finitely many irreducible components. If the blowup of `X` in the vanishing ideal sheaf of `{x}` is normal, `normalizedBlowUpSchemeIsoBlowUp` identifies the normalized blowup with that blowup: the normalization morphism of a normal scheme is an isomorphism, and the isomorphism is that morphism. `normalizedBlowUpSchemeIsoBlowUp_hom_blowUpToBase` (a `simp` lemma, with a reassociated form) says that this isomorphism followed by the blowup morphism is `normalizedBlowUp`; it holds by definition.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/NormalizedBlowUpNagataExtra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
