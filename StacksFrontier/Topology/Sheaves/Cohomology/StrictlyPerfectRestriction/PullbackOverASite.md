# Finality of the inverse image of opens

Module `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.PullbackOverASite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous map g : X → Y of topological spaces, the instance `Stacks.Cohomology.StrictlyPerfectPullback.opensMap_final` says that the inverse-image functor on opens, `Opens.map g` from opens of Y to opens of X, is final. For an open U of X, the comma category consists of the opens V of Y with U ⊆ g⁻¹(V); it contains Y and is closed under binary intersections, so it is cofiltered and hence connected.

The comment at the head of the file states Tag 09U6 (Lemma 20.46.4, pullback of strictly perfect complexes) and the definitions it needs; none of them is in this file, which holds only the instance above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/PullbackOverASite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.StrictlyPerfectPullback.IsDirectSummand`, `Stacks.Cohomology.StrictlyPerfectPullback.IsDirectSummandOfFiniteFree`, `Stacks.Cohomology.StrictlyPerfectPullback.IsFiniteFree`, `Stacks.Cohomology.StrictlyPerfectPullback.IsStrictlyPerfect`, `Stacks.Cohomology.StrictlyPerfectPullback.IsStrictlyPerfect.finite_support`, `Stacks.Cohomology.StrictlyPerfectPullback.IsStrictlyPerfect.mk`, `Stacks.Cohomology.StrictlyPerfectPullback.IsStrictlyPerfect.termwise`, `Stacks.Cohomology.StrictlyPerfectPullback.pullback_isLeftAdjoint`, `Stacks.Cohomology.StrictlyPerfectPullback.pullback_isStrictlyPerfect`, `Stacks.Cohomology.StrictlyPerfectPullback.pushforwardIsRightAdjoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
