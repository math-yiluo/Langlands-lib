# Generation and immersivity of a restricted Bertini linear system

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniVanishingCut`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `Y → X` with X over a field k, `pullbackSectionsLinear` gives the k-linear map on global sections of any module. Additivity is inherited from pullback, and scalar compatibility follows from the structural map of the composite. `isInvertible_of_isInvertibleModule` identifies the invertibility condition with the corresponding sheaf-module instance.

Let L be invertible, I define Z, and `V_m` be the finite-dimensional space of sections of `L^(⊗m)` vanishing on the closed subscheme Z, for `m ∈ ℤ`. For `g : Y → X \ Z`, `cutFamily` attaches the pulled-back family on Y, whose vector space is still `V_m`. If `V_m` generates off Z, `generates_cutFamily` proves generation on Y using pullback of the nonvanishing opens. If g and the original projective morphisms for all the specified finite bases are immersions, `isImmersive_cutFamily` proves the restricted morphism is an immersion for the chosen basis, by identifying it with the composite. Neither infinitude of k nor smoothness of Y is used in these statements; the smooth cut by a member of `V_m` that the module docstring announces is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniVanishingCut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 6 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SectionsVanishingOnSubscheme.SmoothOffSupport`, `Stacks.SectionsVanishingOnSubscheme.cutFamily_sectionOf`, `Stacks.SectionsVanishingOnSubscheme.exists_smoothOffSupport_sup_zeroScheme`, `Stacks.SectionsVanishingOnSubscheme.smoothOffSupport_bot`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
