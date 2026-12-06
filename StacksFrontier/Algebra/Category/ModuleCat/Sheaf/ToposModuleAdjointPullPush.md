# The inverse-image and direct-image counit on ring sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleAdjointPullPush`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Sh(C) ⟶ Sh(D)` be a morphism of topoi and `O` a sheaf of rings on the source. Assume forgetting rings to sets preserves the sheaf condition on both sites. No commutativity or smallness is required, and the sites can use different section universes.

The map `Stacks.Sheaves.ToposPushforward.ringCounit : f⁻¹f_*O ⟶ O` assembles the ring homomorphisms `ringCounitApp` on sections. They are obtained from the counit of the adjunction on set sheaves, evaluated by `counitSections`. Preservation of ring operations follows by comparing transport along the composite functor with successive transport and using naturality of the operations. The equality `ringSheafMap_ringCounit` identifies the underlying set-sheaf map with the counit. The theorem `ringSheafMap_ringUnit_comp_pushforward_map_ringCounit` gives the triangle identity `f_*O ⟶ f_*f⁻¹f_*O ⟶ f_*O` on underlying set sheaves.

The module docstring also describes an adjunction for module sheaves, which is not constructed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposModuleAdjointPullPush.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 5 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.RingedToposModules.adjointPullPushModulesHomEquiv`, `Stacks.Sheaves.RingedToposModules.adjointPullPushModulesHomEquiv_naturality_left`, `Stacks.Sheaves.RingedToposModules.adjointPullPushModulesHomEquiv_naturality_right`, `Stacks.Sheaves.RingedToposModules.directImageModulesOverPushforwardRing`, `Stacks.Sheaves.RingedToposModules.tensorInverseImageAdjDirectImageModules`, `Stacks.Sheaves.RingedToposModules.tensorInverseImageModules`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
