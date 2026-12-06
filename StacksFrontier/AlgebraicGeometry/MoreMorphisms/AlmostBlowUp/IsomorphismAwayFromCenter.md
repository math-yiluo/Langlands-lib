# When a closed subscheme restricts to the entire open

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.AlmostBlowUp.IsomorphismAwayFromCenter`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf J on a scheme X (`X.IdealSheafData`) and an open U ⊆ X, `restrict_isIso_iff_comap_bot` says that the restriction over U of the closed immersion `J.subschemeι` is an isomorphism exactly when the inverse-image ideal `J.comap U.ι` on U is ⊥. The restricted closed immersion is identified with the closed immersion of the inverse-image ideal through `J.comapIso U.ι` and the comparison of pullback and restriction; a closed immersion is an isomorphism precisely when its kernel ideal is ⊥. This is an isomorphism of schemes, not just a statement about underlying point sets. The module docstring also announces results on the ideal of sections supported on a closed set and on almost blowup squares; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/AlmostBlowUp/IsomorphismAwayFromCenter.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isIso_restrict_compl_support`, `AlgebraicGeometry.isIso_restrict_iff_le_supportedSectionsIdeal`, `AlgebraicGeometry.supportedSectionsIdeal_eq_complementKernel`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
