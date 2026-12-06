# Vanishing of the internal Hom differential

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplexVanishingDifferential`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file works with any realization H of the internal Hom complex (`SheafHomComplex`) of K and L on a ringed site with all three universes equal (`RingedSite.{u, u, u}`). `homSection_eq_zero` tests vanishing of a homogeneous internal Hom section by all its evaluations on further local sections in the relevant degrees. `SheafHomComplex.d_eq_zero` uses the two terms of the Hom differential: if the target differential is zero and all evaluations on the image of the source differential vanish, the Hom differential is zero.

`d_eq_zero_of_single` treats a target module placed in degree zero. Its differentials are zero and evaluations in other target degrees vanish because those terms are zero. It therefore only assumes the evaluation condition for the component landing in degree zero.

Two auxiliary lemmas, `Stacks.SheafOfModules.zero_val_app_apply` and `Stacks.SheafOfModules.section_eq_zero_of_isZero`, say that the zero morphism acts as zero on sections and that every section of a zero object is zero.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplexVanishingDifferential.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
