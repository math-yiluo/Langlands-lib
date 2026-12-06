# The standard and locally small derived-category models

Module `StacksFrontier.Homology.DerivedCategory.GrothendieckModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be a Grothendieck abelian category, locally small in a universe w (`IsGrothendieckAbelian.{w} C`). `locallySmall_standardDerivedCategory`: the standard model of the derived category (`HasDerivedCategory.standard C`) is locally w-small, because the model of Tag 079Q, with morphisms in `Type w`, exists. The equivalence `grothendieckModelEquiv` between the standard model and the model of Tag 079Q is `ShrinkHoms.equivalence`, which shrinks the morphism types and leaves the objects unchanged. The theorem `grothendieckModelEquiv_comp_Q` states that the standard localization functor followed by this equivalence equals the localization functor of the Tag 079Q model; it holds by `rfl`.

The module docstring also announces the comparison of derived functors of an exact functor computed at the two models, and the statements that the equivalence and its inverse are the identity on objects; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/GrothendieckModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Injectives.grothendieckModelEquiv_functor_obj`, `Stacks.Injectives.grothendieckModelEquiv_inverse_obj`, `Stacks.Injectives.mapDerivedCategoryModelIso`, `Stacks.Injectives.mapDerivedCategoryObjIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
