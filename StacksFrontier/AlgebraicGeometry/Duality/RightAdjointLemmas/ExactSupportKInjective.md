# Computing derived sheaf Hom with exact support on K-injective complexes

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.ExactSupportKInjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed quotient morphism i : Z ⟶ X of ringed spaces, with derived categories at `HasDerivedCategory.standard`, `isKInjective_sheafHomExactSupport` shows that termwise sheaf Hom with exact support sends a K-injective complex I of 𝒪_X-modules to a K-injective complex of 𝒪_Z-modules. The functor is right adjoint to the exact pushforward i_*, and the adjoint criterion for K-injectivity applies.

`isIso_derivedSheafHomExactSupportComparison_app` shows that the comparison map of the total right derived functor, on the homotopy category, is invertible at a K-injective complex. `derivedSheafHomExactSupportCochainComparison` compares termwise exact-support Hom followed by localization with localization followed by the derived functor; `derivedSheafHomExactSupportCochainComparison_app` writes its component as the homotopy-category comparison between the two canonical identifications of the localization functors, so `isIso_derivedSheafHomExactSupportCochainComparison_app` makes it invertible at K-injective complexes. `derivedSheafHomExactSupportKInjectiveIso` takes the inverse of this component, computing the derived value at I by the termwise value, and `derivedSheafHomExactSupportKInjectiveIso_natural` gives naturality on chain maps between K-injective complexes. There is no assertion that the comparison is invertible for arbitrary representatives.

The module docstring also announces a separate statement naming the inverse of this isomorphism; it is not in the file, though the isomorphism is defined as the inverse of the comparison component.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportKInjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.derivedSheafHomExactSupportKInjectiveIso_inv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
