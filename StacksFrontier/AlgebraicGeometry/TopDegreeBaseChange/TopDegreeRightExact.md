# Right exactness in a top derived degree

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreeRightExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor F between abelian categories with enough injectives in the source, applying the integer-indexed right derived functors `F.rightDerivedPlus n` to a short exact sequence 0 → X₁ → X₂ → X₃ → 0 gives in each degree n maps Rⁿ F(X₁) → Rⁿ F(X₂) → Rⁿ F(X₃) that compose to zero (`rightDerivedPlus_map_f_comp_map_g`) and form an exact sequence (`exact_map_rightDerivedPlus`). The second map in degree n₀ is an epimorphism if R^{n₀+1} F(X₁) vanishes (`epi_rightDerivedPlus_map_g_of_isZero`): the connecting map out of the third term has zero target. `exact_and_epi_map_rightDerivedPlus_of_isZero` combines the two. All are read off the homology sequence of the image under the derived functor of the distinguished triangle of the short exact sequence. These give the right-exactness ingredient of Tag 0EX3 (b) when a geometric application provides a vanishing bound.

The module docstring also announces the versions for the pushforward of modules along a morphism of schemes; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopDegreeRightExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeBaseChange.epi_rightDerivedPlus_pushforward_map_of_isZero`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.epi_rightDerivedPlus_pushforward_map_of_vanishes`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.exact_and_epi_rightDerivedPlus_pushforward_of_vanishes`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
