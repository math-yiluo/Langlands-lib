# Compatibility of Hom comparison with composition

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.HomComplexCompositionComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `strictlyPerfectHomComparison_composition` compares composition on ordinary internal Hom complexes with composition on derived internal Homs. On the ordinary side the composite is read in the derived category after applying the map from derived tensor to ordinary total tensor. The theorem states that this route followed by comparison equals the route comparing both factors first and then composing in derived internal Hom, for arbitrary complexes `K`, `L`, `M`. The setting is a ringed site with sheafification of abelian groups and `WEqualsLocallyBijective`, additivity and map-bifunctor hypotheses on the sheaf tensor product, a derived category, a chosen derived tensor product `T` and a chosen derived internal Hom `Hd`.

The proof starts with K-injective middle and target complexes (`strictlyPerfectHomComparison_composition_of_isKInjective`), where the comparison is the inverse of the model comparison. Dinaturality in the middle, together with Stacks 0A95 at a K-injective target, releases the middle complex (`strictlyPerfectHomComparison_composition_of_isKInjective_target`); naturality in the target (`strictlyPerfectHomComparison_naturality_target`) then releases the target along its K-injective augmentation. The comparison identity does not assert that the ordinary-to-derived maps are invertible for arbitrary source complexes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexCompositionComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
