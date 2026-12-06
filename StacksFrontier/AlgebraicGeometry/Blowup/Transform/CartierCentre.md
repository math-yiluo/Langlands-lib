# The blowup in a Cartier centre

Module `StacksFrontier.AlgebraicGeometry.Blowup.Transform.CartierCentre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If I is the ideal sheaf of an effective Cartier divisor on a scheme X, `isIso_blowUpToBase_of_isEffectiveCartierDivisor` states that the blowup morphism of X in I is an isomorphism (Tag 0807). It restates `Stacks.Blowup.isIso_blowUpToBase_of_isEffectiveCartierDivisor` of an imported file in the namespace `AlgebraicGeometry`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Transform/CartierCentre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
