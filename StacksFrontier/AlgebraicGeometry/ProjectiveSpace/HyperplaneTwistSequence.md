# Twisting a short exact sequence along a closed immersion

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `i : H ⟶ X` be a closed immersion and `L` an invertible module on `X`. `twistModule` tensors a module `F` with the integer tensor power `L^{⊗ d}`, written `F(d)`, using powers of the inverse for negative `d`. `pullbackTensorPowModuleIntIso` compares the pullback of these powers with the powers of the pulled-back module; `pushforwardTwistModuleIso` uses this comparison and the projection formula to identify `i_*G ⊗ L^{⊗ d}` with `i_*(G ⊗ (i^*L)^{⊗ d})` up to isomorphism.

Given maps making `F(-1) ⟶ F ⟶ i_*G` a short complex, `twistedSequenceIso` identifies its tensor by `L^{⊗ d}` with `twistedSequence`, `F(d - 1) ⟶ F(d) ⟶ i_*(G(d))`, via the addition of powers (`twistTwistIso`) and the pushforward comparison. `shortExact_twistedSequence` preserves short exactness under this operation, since tensoring by an invertible module is an equivalence and preserves finite limits and colimits.

If `G(d)` is quasi-coherent, `cohomologyHyperplaneIso` compares `Hʲ(X, i_*(G(d)))` with `Hʲ(H, G(d))`, the latter restricted along the ring map `i^♯` on global sections. This uses affineness of the closed immersion. The initial short exactness and the quasi-coherence for the cohomology comparison are separate hypotheses. The module docstring also announces the twists on a hyperplane of projective space, the pullback of a twisted module and the long exact cohomology sequence with its maps; those results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0EGK](https://stacks.math.columbia.edu/tag/0EGK) | `pushforwardTwistModuleIso` | the projection formula clause: i_*(G(d)) = i_*G ⊗ O(d), by [Stacks, Tag 01E8] at a closed immersion |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.4.5 | `pullbackTensorPowModuleIntIso` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/HyperplaneTwistSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 16 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.HyperplaneTwistSequence.cohomologyConnectingMap`, `Stacks.AlgebraicGeometry.HyperplaneTwistSequence.cohomologyToHyperplaneMap`, `Stacks.AlgebraicGeometry.HyperplaneTwistSequence.exact_cohomology_twistedSequence`, `Stacks.AlgebraicGeometry.HyperplaneTwistSequence.function_exact_of_iso_mk`, `Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTwistModuleIso`, `Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTwistOverIso`, `Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt`, `Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoNegSucc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
