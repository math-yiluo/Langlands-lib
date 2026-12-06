# Coproduct preservation by a right adjoint

Module `StacksFrontier.CategoryTheory.Triangulated.RightAdjointCoproductsFamily`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For additive adjoints L ⊣ R between the indicated pretriangulated categories, with L compatible with shifts, suppose the target of R has a weak triangulated generating family of compact objects whose images under L are compact. Then `preservesColimitsOfShape_discrete_of_isCompactObject_map_ofObj` shows that R preserves coproducts in the universe in which compactness is tested.

The proof tests the coproduct comparison on shifts of the generators. Compactness on both sides and adjunction make the resulting maps on Hom groups bijective; weak generation then detects the isomorphism. `preservesCoproducts_of_isCompactlyGenerated_of_isCompactObject_map` applies this, for every index type `I : Type w`, to the compact generating family given by `IsCompactlyGenerated.{w} D`, assuming that `L` carries every compact object to a compact object.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/RightAdjointCoproductsFamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
