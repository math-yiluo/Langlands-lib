# Stalks of pulled-back complexes are base changes

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.PullbackStalkComplexes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces, with one universe. `Stacks.SheafOfModules.KFlatPullback.pullbackStalkComplexes` proves the hypothesis `PullbackStalkComplexes` of `PullbackOnRingedSpaces` with no assumptions: for a point x of X and a complex M of 𝒪_Y-modules, the stalk complex of f^*M at x is isomorphic to the extension of scalars of the stalk complex of M at f(x) along the germ map 𝒪_{Y,f(x)} → 𝒪_{X,x} (Tag 0098 for complexes). It is `Stacks.RingedSpace.stalkModulePullbackComplexIso` evaluated at M.

With this hypothesis discharged, `kFlat_pullback_of_stalkCriterion` states that the degreewise pullback of a K-flat complex of 𝒪_Y-modules is a K-flat complex of 𝒪_X-modules, granted only `StalkCriterion` (the stalk criterion of Tag 06YB) as an argument. `kFlat_modulePullback_of_stalkCriterion` is the same statement in the spellings `StacksDraft.KFlat.modulePullback` and `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat`.

The docstring cites Tags 0098, 06YB and 06YC.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/PullbackStalkComplexes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
