# Computing a localization and left derived functors by resolutions

Module `StacksFrontier.CategoryTheory.Localization.LeftDerivedByResolutions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose a morphism property W admits a right calculus of fractions. A full subcategory of resolving objects, meaning each object receives a W-map from such an object, induces an equivalence after localization: the inclusion `inclusionLocalizerMorphism W P` is a localized equivalence (`isLocalizedEquivalence_inclusionLocalizerMorphism`) and a left derivability structure (`isLeftDerivabilityStructure_inclusionLocalizerMorphism`). The resolving condition is the instance `HasLeftResolutions`, equivalent to the explicit condition by `hasLeftResolutions_inclusionLocalizerMorphism_iff`. The proof compares right fractions through the inclusion (`imageRightFraction_map`, with `full_of_essSurj` and `faithful_of_essSurj`), shows that W restricted to the resolving objects keeps a right calculus of fractions (`hasRightCalculusOfFractions_inverseImage_ι`), and establishes the connectedness and arrow-resolution conditions (`isConnected_leftResolution`, `hasLeftResolutions_arrow`) that make it a left derivability structure.

A functor that inverts W-maps between resolving objects then has a pointwise total left derived functor (`hasPointwiseLeftDerivedFunctor_of_hasLeftResolutions`, via `hasPointwiseLeftDerivedFunctor_of_derives` for any left derivability structure). The comparison `α` of any left derived functor is invertible on resolving objects (`isIso_app_of_hasLeftResolutions`). Conversely, a candidate functor on the localization with a comparison to the original functor that is invertible on those objects is a left derived functor (`isLeftDerivedFunctor_of_isIso_app_of_hasLeftResolutions`). The comparison to the total left derived functor is an isomorphism there, and every localized object is isomorphic to the image of a resolution, which proves it globally. Both the explicit resolution hypothesis (`hasPointwiseLeftDerivedFunctor_of_resolutions`, `isIso_app_of_resolutions`, `isLeftDerivedFunctor_of_isIso_on_resolutions`) and instance-based variants are provided.

The module docstring also announces that such a left derived functor stays one after postcomposition and a uniqueness statement for comparisons; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Localization/LeftDerivedByResolutions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 22 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.LeftDerivedByResolutions.exists_leftDerivedIso_of_hasLeftResolutions`, `CategoryTheory.LeftDerivedByResolutions.exists_leftDerivedIso_of_resolutions`, `CategoryTheory.LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_hasLeftResolutions`, `CategoryTheory.LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
