# Representing sections by free Yoneda sheaves

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteObjectCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object U of a site whose abelian presheaves admit sheafification, `freeYonedaSheaf J U` is the sheafification of the free abelian presheaf on the representable presheaf of U. Maps from it into an abelian sheaf correspond to sections over U (`freeYonedaSheafHomEquiv`), naturally in the target sheaf (`freeYonedaSheafHomEquiv_comp`), by the sheafification adjunction, the free abelian group adjunction and Yoneda. Two auxiliary results, `hasPointwiseLeftKanExtension_op` and `hasPointwiseRightKanExtension_op`, give pointwise left and right Kan extensions along `G.op` for any functor `G` out of a site that is essentially small in its morphism universe `a`, for presheaves valued in `Ab.{a}`: the comma categories are essentially small.

The module docstring announces that restriction along a continuous and cocontinuous functor does not change cohomology over an object, with the supporting comparisons; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/BigSiteObjectCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 5 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.BiggerSite.cohomologyPresheafFunctorIso`, `Stacks.Cohomology.BiggerSite.extChgUnivAddEquiv_extFunctorObj_map`, `Stacks.Cohomology.BiggerSite.extFunctorObjFreeYonedaIso`, `Stacks.Cohomology.BiggerSite.extFunctorObjIsoChgUniv`, `Stacks.Cohomology.BiggerSite.freeYonedaSheafPullbackHomEquiv`, `Stacks.Cohomology.BiggerSite.freeYonedaSheafPullbackHomEquiv_comp`, `Stacks.Cohomology.BiggerSite.freeYonedaSheafPullbackIso`, `Stacks.Cohomology.BiggerSite.hasExt_sheaf`, `Stacks.Cohomology.BiggerSite.hasInjectiveResolutions_sheaf`, `Stacks.Cohomology.BiggerSite.isGrothendieckAbelian_sheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
