# Localizing the tensor bifunctor on K-flat representatives

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Bifunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`kFlatComplexes` is K-flatness as a property of cochain complexes of sheaves of modules on a ringed site. `kFlatComplexQ_isLocalization` identifies the functor from its full subcategory to the derived category as localization at the induced quasi-isomorphisms, using availability of K-flat resolutions. `kFlatTensorToDerived` tensors a K-flat complex in the first variable with an arbitrary complex in the second and takes its derived class. `kFlatTensorToDerived_inverts` shows that it inverts quasi-isomorphisms between K-flat complexes in the first variable and all quasi-isomorphisms in the second, from the corresponding statements on tensoring with K-flat complexes.

`derivedTensorBifunctor` descends this bifunctor along both localizations (`derivedTensorBifunctorLifting`). The lifting isomorphism `kFlatComparisonNatIso` gives `kFlatComparison`, which identifies the derived tensor product of the classes of A and L with the class of their total tensor complex whenever A is K-flat, for arbitrary L; `kFlatComparison_naturality` checks compatibility with chain maps in both variables.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Bifunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
