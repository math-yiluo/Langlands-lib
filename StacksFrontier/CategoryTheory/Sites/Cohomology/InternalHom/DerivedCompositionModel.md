# A direct cochain model for derived Hom composition

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCompositionModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file assumes, on a ringed site, sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable, existence of all total tensor complexes, and a derived category of `O`-modules.

For complexes `K`, `L`, `M` with `L`, `M` K-injective and `SheafHom(K, L)` K-flat, `derivedCompositionModel` defines the morphism `RSheafHom(L, M) ⊗^L RSheafHom(K, L) ⟶ RSheafHom(K, M)` directly from the ordinary composition. The internal-Hom comparison `derivedSheafHomComparison` and the K-flat tensor comparison `derivedSheafHomTensorComparison` identify its source with the class of the ordinary tensor complex; the comparison `tensorTotalIsoTensorComplex` of the two total tensor complexes, the composition morphism `(compositionConstruction X).comp` of Stacks 0A91, and the inverse target comparison give its output.

For any pair of complexes, `kFlatHomResolution` chooses a K-flat replacement of the ordinary Hom complex and `kFlatHomResolutionMap` its augmentation. `isKFlat_kFlatHomResolution` and `quasiIso_kFlatHomResolutionMap` give the resolution properties, so `isIso_Q_map_kFlatHomResolutionMap` inverts the augmentation in the derived category. This does not assert K-flatness of the unreplaced Hom complex.

The module docstring also announces a second version of derived composition without the flatness hypothesis, computed on this resolution; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCompositionModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedCompositionOfKInjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
