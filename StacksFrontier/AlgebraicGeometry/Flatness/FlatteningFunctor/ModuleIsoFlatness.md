# Relative flatness under a module isomorphism

Module `StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctor.ModuleIsoFlatness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed spaces f : X → Y, an isomorphism F ≅ G of 𝒪_X-modules, and F flat over Y, `AlgebraicGeometry.isFlatOver_of_moduleIso` proves that G is flat over Y. At each x the stalk isomorphism transfers flatness over 𝒪_{Y,f(x)} via `isFlatOverAt_of_moduleIso`.

The comparison isomorphism of pullbacks and the invariance of flatness under composing the morphism with an isomorphism, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/ModuleIsoFlatness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isFlatOver_comp_iso`, `AlgebraicGeometry.isFlatOver_comp_iso_iff`, `AlgebraicGeometry.isFlatOver_overPullback_map_iff`, `AlgebraicGeometry.schemeModulePullbackCompIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
