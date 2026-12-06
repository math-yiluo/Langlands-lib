# Composing derived pushforwards along closed immersions

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PushforwardClosedImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For exact additive functors between abelian categories with derived categories, the induced functors on derived categories respect natural isomorphisms (`mapDerivedCategoryCongr`) and composition: an isomorphism `F ⋙ G ≅ H` induces `F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ H.mapDerivedCategory` (`mapDerivedCategoryCompIsoOfCompIso`). `mapDerivedCategoryPushforwardComp` applies this to the exact pushforwards of composable closed immersions of schemes.

`isPseudoCoherentFromAfterPushforward_comp_iff` then identifies m-pseudo-coherence after pushforward along the composite with m-pseudo-coherence after applying the two derived pushforwards in order. This changes the expression for the tested object, rather than asserting that either pushforward is automatically pseudo-coherent.

The module docstring also announces Stacks 09VC assuming Stacks 09VA (independence of the closed immersion into an affine space, given transport of pseudo-coherence along closed immersions of affine spaces); that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardClosedImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_of_transport`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
