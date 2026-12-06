# Pullback of a global section

Module `StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes f : X → Y and a sheaf F of 𝒪ᵧ-modules, `pullbackGlobalSections` maps Γ(Y,F) to Γ(X,f^*F). It evaluates the pullback–pushforward unit on the whole open of Y and identifies its preimage with the whole open of X. The definition does not require quasi-coherence or a covering hypothesis. The other definitions listed in the module docstring (a member of the family regarded as a scheme over the target, the pairwise fibre products and their projections) are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/EffectiveEpi/QuasicoherentSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.affineOver`, `AlgebraicGeometry.pairwiseFst`, `AlgebraicGeometry.pairwiseOver`, `AlgebraicGeometry.pairwiseSnd`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
