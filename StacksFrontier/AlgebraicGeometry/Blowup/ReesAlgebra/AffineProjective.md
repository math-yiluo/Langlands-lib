# An affine blowup immersed in projective space with its twist

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.AffineProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be an affine scheme and `I` ideal sheaf data on `X` whose ideal of global sections is finitely generated. `exists_isImmersion_blowUp_projectiveSpaceOver` gives `n` and an immersion `r : blowUp I ⟶ projectiveSpaceOver n X` whose composite with the projection to `X` is `blowUpToBase I`, together with an isomorphism from `blowUpTwist I 1` to the pullback along `r` of the twisting sheaf of the projective space. The module docstring calls this part (1) of Tag 02NS over an affine base.

The proof takes a finite set `g` of global degree-one sections of the Rees algebra spanning its degree-one piece, the generation of the Rees algebra in degree one, and the surjectivity of its degree-zero identification; these are the hypotheses of `Stacks.RelativeProj.Situation.topImmersion`, which supplies `r` with its three properties, and `n` is the cardinality of `g`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebra/AffineProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
