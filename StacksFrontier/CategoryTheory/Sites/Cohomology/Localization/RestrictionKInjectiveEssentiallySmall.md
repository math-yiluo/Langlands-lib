# K-injective restriction to a slice of an essentially small site

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.RestrictionKInjectiveEssentiallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site `(C, J)` whose morphisms, ring and module sections lie in a common universe `u`, and let `C` be essentially `u`-small, without requiring that its objects themselves lie in `u`. Given weak sheafification and the local-bijection condition on the site and on its slice at `U`, `Stacks.Sites.ExtensionByZero.OfEssentiallySmall.extensionByZero_exact` proves exactness of extension by zero along `C/U ⥤ C`: it is a left adjoint preserving monomorphisms. Its right adjoint, restriction to `C/U`, is additive (`additive_overFunctor_of_essentiallySmall`, an instance). The theorem `Stacks.Cohomology.Localization.isKInjective_over_of_essentiallySmall` applies the adjunction with exact left adjoint to show that degreewise restriction preserves K-injectivity.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Localization/RestrictionKInjectiveEssentiallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
