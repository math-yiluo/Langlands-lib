# Comparing the canonical and monoidal derived tensors

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.CanonicalDerivedTensorComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of commutative rings on a small site, with sheafification for abelian groups, `WEqualsLocallyBijective` and a derived category D(Mod(R)) assumed. `kFlatComplexQ_isLocalization`: D(Mod(R)) is the localization of the K-flat complexes (`KFlatComplexes`, functor `kFlatComplexQ`) at the quasi-isomorphisms between them.

`derivedBifunctorTensorIso`: the derived tensor bifunctor `derivedBifunctor` of the K-flat bifunctor construction is naturally isomorphic to the bifunctor `T.tensor` of any derived tensor product T of Tag 06YU. Both descend the same total tensor on pairs of K-flat complexes along `kFlatComplexQ` in each variable (`derivedBifunctorLifting` and `tensorLifting`, from the one-sided comparison `comparisonRight` and the field `T.comparison`), and the isomorphism is `Localization.lift₂NatIso` of the identity. `derivedBifunctorTensorIso_hom_app_app`: on a K-flat pair the isomorphism is the one-sided comparison followed by the inverse comparison of T. `canonicalTensorIso` specializes to the canonical derived tensor product, and `monoidalTensorCanonicalIso`, composing with `derivedTensorBifunctorIso`, identifies the curried tensor of `derivedMonoidal R` with `derivedTensorProductFunctor R`. The endpoint is a natural isomorphism of bifunctors, not definitional equality or a construction of new coherence maps.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/CanonicalDerivedTensorComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
