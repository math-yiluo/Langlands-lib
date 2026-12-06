# Agreement of submodule sheaves on opens

Module `StacksFrontier.AlgebraicGeometry.SubmoduleAgree.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If two submodule sheaves `N`, `M` of an `𝒪_X`-module `F` have the same restriction to an open `W`, `obj_eq_of_restrictTo_eq` gives equality of their sections over every open `Z ≤ W`. The equality holds by definition over the image open `W.ι ''ᵁ (W.ι ⁻¹ᵁ Z)`, which lies in `Z` and contains every point of `Z`, so locality of the submodules gives it over `Z`. For an open immersion `f : Y ⟶ X`, `coRestrict_restrictTo_obj_of_le` says that the co-restriction along `f` of the restriction of `M` has the same sections as `M` over each open contained in the range of `f`; off the range the co-restriction imposes no condition. `coRestrict_restrictTo_obj_of_le_opens` specializes to an open inclusion.

`pairOpens` and `pairPieces` package two opens and two submodules with matching indices. `agree_pair` proves the agreement condition `Agree` of the glueing step for the pair when the two submodules have the same sections over every open inside both `U` and `V`, and `iSup_pairOpens` identifies the union of the two opens as `U ⊔ V`.

The module docstring also announces agreement results for a general family (from a common ambient submodule, and for families of co-restricted restrictions); these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SubmoduleAgree/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 13 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SubmoduleAgree.agree_coRestrict_of_restrictTo_eq`, `Stacks.AlgebraicGeometry.SubmoduleAgree.agree_coRestrict_restrictTo`, `Stacks.AlgebraicGeometry.SubmoduleAgree.agree_of_obj_eq`, `Stacks.AlgebraicGeometry.SubmoduleAgree.agree_pair_of_restrictTo_inf_eq`, `Stacks.AlgebraicGeometry.SubmoduleAgree.mem_image_preimage_of_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
