# Naturality of the comparison to derived internal Hom

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.HomComplexComparisonNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For arbitrary source and target complexes, `strictlyPerfectHomComparison_naturality` proves that the ordinary-to-derived internal Hom comparison is contravariantly natural in the source and covariantly natural in the target. The proof pastes the naturality squares for the augmentation, the K-injective model comparison, and passage back from the resolved target. The theorem `strictlyPerfectHomComparison_eq_homComparison_inv` says that at a K-injective target the canonical map is the inverse of the model comparison. These identities do not require strict perfectness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexComparisonNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
