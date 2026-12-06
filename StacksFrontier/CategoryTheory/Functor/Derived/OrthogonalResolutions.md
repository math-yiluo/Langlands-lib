# Derived functors from orthogonal resolutions

Module `StacksFrontier.CategoryTheory.Functor.Derived.OrthogonalResolutions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any functor `L : C ⥤ D` bijective on the Hom sets out of `P` (resp. into `I`), the identity of `L.obj P` is initial in `StructuredArrow (L.obj P) L` (`structuredArrowMkIdIsInitial`; dually `costructuredArrowMkIdIsTerminal`), so every functor has a pointwise right (resp. left) Kan extension along `L` there (`hasPointwiseRightKanExtensionAt_of_bijective`, `hasPointwiseLeftKanExtensionAt_of_bijective`).

Now let `C` be triangulated, `𝒩` a triangulated subcategory and `𝒩.trW` the class of maps whose cones lie in `𝒩`. The localization identifies Hom sets out of a left orthogonal object and into a right orthogonal object. Hence a map of `𝒩.trW` between two objects of the left (resp. right) orthogonal is already an isomorphism (`isIso_of_trW_of_leftOrthogonal`, `isIso_of_trW_of_rightOrthogonal`).

If every object `X` has `s : P ⟶ X` in `𝒩.trW` with `P` left orthogonal, any functor has a pointwise left derived functor, hence a left derived functor (`hasPointwiseLeftDerivedFunctor_of_leftOrthogonal_resolutions`, `hasLeftDerivedFunctor_of_leftOrthogonal_resolutions`). Coresolutions `X ⟶ I` by right orthogonal objects give the right-hand versions. If moreover `𝒩.trW` is saturated multiplicative, `isRightDerivable_and_computesRightDerived_of_rightOrthogonal_resolutions` shows, in the essential-constancy formulation, that `F` is right derivable and every right orthogonal object computes its right derived functor; it applies `rightDerived_everywhereDefined_and_computes` with the isomorphism criterion above. `isRightDerivable_of_rightOrthogonal_resolutions` is its first half.

The module docstring also announces the corresponding left-hand derivability result and closure properties of the orthogonals; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/OrthogonalResolutions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 13 are kept. The 6 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.isLeftDerivable_and_computesLeftDerived_of_leftOrthogonal_resolutions`, `CategoryTheory.ObjectProperty.isLeftDerivable_of_leftOrthogonal_resolutions`, `CategoryTheory.ObjectProperty.leftOrthogonal_of_jointlyEpi`, `CategoryTheory.ObjectProperty.leftOrthogonal_sigma`, `CategoryTheory.ObjectProperty.rightOrthogonal_of_jointlyMono`, `CategoryTheory.ObjectProperty.rightOrthogonal_pi`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
