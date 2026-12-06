# Extending submodule sheaves by a restriction condition

Module `StacksFrontier.AlgebraicGeometry.SubmodulePrimitives.CoRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion `f : Y ⟶ X`, an `𝒪_X`-module `F`, and a submodule sheaf `P` of `F|_Y` (`F.restrict f`), `coRestrictObj` selects the sections over `U ⊆ X` restricting into `P(V)` for every `V ⊆ Y` with `f(V) ⊆ U`. Closure under scalars uses `smul_eq_restrict_smul` and `smul_mem_obj`, which transport scalar multiplication through the section-ring isomorphism for the open immersion.

The resulting presheaf `preCoRestrict` is stable under restriction. `coRestrict` proves the sheaf condition by intersecting the local neighbourhoods in X with the image of V and using locality for P. The defining membership criterion is `mem_coRestrict_iff`. `restrictTo_coRestrict` recovers P on Y: take `U = f(V)` and use that inclusion of image opens is equivalent to inclusion of the original opens.

The module docstring also announces membership over image opens, the adjunction-type criterion for lying below a co-restriction, and monotonicity of co-restriction and restriction; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SubmodulePrimitives/CoRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 8 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SubmodulePrimitives.coRestrict_mono`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.coRestrict_obj`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.le_coRestrict_iff`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.le_coRestrict_restrictTo`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.mem_coRestrictObj_iff`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.mem_coRestrict_image_iff`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.restrictTo_mono`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
