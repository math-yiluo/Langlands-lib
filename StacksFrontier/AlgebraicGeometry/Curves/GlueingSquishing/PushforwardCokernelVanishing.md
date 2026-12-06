# A local scheme isomorphism induces isomorphisms on sections

Module `StacksFrontier.AlgebraicGeometry.Curves.GlueingSquishing.PushforwardCokernelVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isIso_app_of_isIso_morphismRestrict` concerns a scheme morphism `f : X′ → X` whose restriction over an open `W ⊆ X` is an isomorphism. For each open `U ⊆ W`, the map `Γ(X,U) → Γ(X′,f⁻¹U)` is then an isomorphism. The inverse image of `U` in the open subscheme `W` has image exactly `U`. Evaluating the restricted morphism on that open identifies its section map with the original section map followed by a restriction along an equality of opens. The module docstring's main result, vanishing of the cokernel stalks of `𝒪_X → f_* 𝒪_{X′}` on such an open, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/GlueingSquishing/PushforwardCokernelVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.GlueSquishFactor.isZero_stalk_cokernel_structureUnitHom`, `Stacks.GlueSquishFactor.structureUnitHom`, `Stacks.GlueSquishFactor.surjective_stalkLinearMap_structureUnitHom`, `Stacks.GlueSquishFactor.unitModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
