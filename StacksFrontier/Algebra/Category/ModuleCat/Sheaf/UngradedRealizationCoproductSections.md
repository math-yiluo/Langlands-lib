# Coproduct injections into the ungraded realization of a graded module

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UngradedRealizationCoproductSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings R on a site with weak additive-group sheafification and locally bijective weak equivalences, `Stacks.sheafification_map_inclHom_comp_sheafifyDirectSumIso_hom` compares the sheafified i-th inclusion of the objectwise direct sum of a family of module sheaves with the i-th sheaf coproduct injection preceded by the counit. Both sides are legs of the colimit comparison; the inverse version also holds.

Let A be a commutative graded sheaf of algebras and M a graded module over A. Assume sheafification for rings and the locally bijective weak-equivalence criterion also for rings. For M with zero pieces in negative degrees, `SheafOfModules.GradedModule.coprodIsoUngradedSheaf_hom_sigma_ι` says that the coproduct comparison sends a degree-n injection of x to `M.ungradedIncl n x`. It applies the injection comparison, the sheafification adjunction on unit images, and `coprodDirectSumHom_of`.

`ungradedIncl_smul_ungradedIncl` computes the action of the ungraded realization of A on that of M for any integer degrees: a degree-k algebra section carries a degree-n module section to the inclusion of the homogeneous action in degree n + k. `coprodIsoUngradedSheaf_hom_sigma_ι_smul` reads this through the comparison: for natural degrees with n + k = m, the product is the image of the m-th coproduct injection of the homogeneous action, transported along n + k = m.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealizationCoproductSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
