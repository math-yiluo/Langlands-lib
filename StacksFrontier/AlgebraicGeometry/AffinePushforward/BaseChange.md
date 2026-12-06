# The base-change transformation and restriction of pullback

Module `StacksFrontier.AlgebraicGeometry.AffinePushforward.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative square with f : X → S, f′ : X′ → S′, g : S′ → S and g′ : X′ → X, `pushforwardSquareIso` identifies f_* g′_* with g_* f′_* by compatibility of pushforward with composition. Its mate for the two pullback–pushforward adjunctions is `baseChangeNatTrans`, from g^* f_* to f′_* (g′)^*. It is defined for a commutative square; no invertibility is asserted.

For any open V in S, `pullbackRestrictIso` identifies restriction of f^*M to f⁻¹(V) with pullback of M|V along the restricted map. The corresponding right adjoints are pushforwards along the same composite, so uniqueness of the left adjoint gives the isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffinePushforward/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
