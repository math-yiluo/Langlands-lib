# Detecting invertibility of module maps by pullback

Module `StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctors.IsomorphismLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `AlgebraicGeometry.Scheme.Modules`, `isIso_pullback_comp_map_iff` identifies invertibility of the pullback of a module map along a composite with invertibility of the iterated pullback, by the composition isomorphism. `isIso_pullback_map_iff_of_isIso` shows that pullback along an isomorphism detects invertibility: pull back again by the inverse. `isIso_of_isIso_pullback_ι` detects invertibility on an open cover by identifying pullback along each inclusion with restriction and applying locality of isomorphisms of sheaves of modules. No finite generation or finite presentation is required for these detection lemmas.

The descent of the isomorphism condition after base change from an inverse limit of affine schemes to one of its stages (Tag 05MJ), announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctors/IsomorphismLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isIso_pullback_map_of_comp`, `Stacks.Flatness.ModuleMapBaseChangeSituation.exists_isIsomorphismAfterBaseChange_of_isColimit`, `Stacks.Flatness.ModuleMapBaseChangeSituation.exists_stage_chart_isIso_pullback`, `Stacks.Flatness.ModuleMapBaseChangeSituation.isomorphismFunctor_preservesColimit_of_isAffine`, `Stacks.Flatness.ModuleMapBaseChangeSituation.pullback_isIso_iff_of_factorsThrough_chart`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
