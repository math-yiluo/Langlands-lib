# Comparing stalk structures for module pullback

Module `StacksFrontier.AlgebraicGeometry.NonvanishingPullback.StalkBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file relates the stalks used in the tensor-product description of pullback to the stalks used to test nonvanishing. It identifies both the action of the local ring on a module stalk and the comparison map between structure sheaf stalks.

In `Stacks.NonvanishingPullback`, `stalkModule_eq` identifies the module instance used by the tensor-stalk construction with the one used by `Stacks.NonvanishingTrivialize` for a sheaf of modules on a ringed space. The equality is definitional. The scheme version `stalkModule_eq_scheme` gives `mem_maximalSmul_iff`, which identifies membership in `Stacks.ModuleStalk.maximalSmul` with membership in the maximal ideal times the stalk in the tensor-stalk module structure.

For a morphism of ringed spaces, `commStalkRingMap_germ` sends the germ of a local section to the germ of its image under the structure sheaf map. Comparing this formula on germ representatives proves `commStalkRingMap_eq_stalkMap` for schemes. The lemma `isLocalHom_commStalkRingMap` then follows from locality of scheme stalk maps.

The germ formula uses a common universe for the spaces and rings. The stalk-module comparison also takes its module in that universe. The stalk-map identification and locality are proved for morphisms of schemes only; the locally ringed space versions announced in the module docstring are not in the file.

See Tag 0098, Tag 01CB, Tag 01CY and Tag 0H78.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingPullback/StalkBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.NonvanishingPullback.commStalkRingMap_eq_stalkMap_lrs`, `Stacks.NonvanishingPullback.isLocalHom_commStalkRingMap_lrs`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
