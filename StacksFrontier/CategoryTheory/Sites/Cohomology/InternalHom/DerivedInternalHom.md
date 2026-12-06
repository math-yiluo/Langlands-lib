# Constructing derived internal Hom

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedInternalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (universes `RingedSite.{u, u, u}`), apply ordinary internal Hom of complexes after replacing the target by its chosen functorial K-injective resolution (`kInjectiveResolution`, with augmentation `kInjectiveAugmentation`), then pass to the derived category; this is `derivedSheafHomModel`. It inverts quasi-isomorphisms in both variables, contravariantly in the source and covariantly in the target (`derivedSheafHomModel_inverts`, using `quasiIso_kInjectiveResolution_map`). The universal property of localization therefore gives the derived internal Hom bifunctor `derivedSheafHomBifunctor`.

The file provides its model comparison `derivedSheafHomResolutionComparison` for an arbitrary target and the comparison `derivedSheafHomComparison` with ordinary Hom when the target is already K-injective, using the augmentation of that target. It proves naturality of these identifications in both variables (`derivedSheafHomResolutionComparison_naturality`, `derivedSheafHomComparison_naturality`) and packages the bifunctor and comparison data as the structure `DerivedInternalHom`, with `exists_derivedInternalHom` (built from `derivedSheafHomBifunctor` and `derivedSheafHomComparison`). The datum `canonicalDerivedInternalHom` is chosen from that existence statement by `Classical.choice`, so it is not known to be that particular one.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedInternalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 25 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedInternalHomFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
