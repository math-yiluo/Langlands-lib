# Essential finite presentation on stalks

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.StalkMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The map on sections for an open of the source contained in the inverse image of a target open commutes with passing to germs and the stalk map (`Stacks.AlgebraicGeometry.germ_comp_appLE_eq_stalkMap_comp_germ`). As a consequence, a morphism locally of finite presentation induces essentially finitely presented maps on local rings (`essentiallyOfFinitePresentation_stalkMap`); no flatness is assumed. Choose affine opens around the two points and use the finite presentation of the section-ring map, then localize at the corresponding primes.

References: Stacks Project, Lemma 37.13.8 (Tag 05I8), and Tag 00QM.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/StalkMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
