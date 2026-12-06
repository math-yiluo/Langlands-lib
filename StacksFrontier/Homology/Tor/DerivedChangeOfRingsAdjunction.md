# Derived extension is left adjoint to derived restriction

Module `StacksFrontier.Homology.Tor.DerivedChangeOfRingsAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : R →+* A` be a homomorphism of commutative rings, with modules in one universe above both ring universes and with any models of `D(R)` and `D(A)` given as `HasDerivedCategory` instances. Restriction of scalars is exact and descends directly to the derived categories as `(ModuleCat.restrictScalars f).mapDerivedCategory`.

- `derivedExtensionScalarsAdjunction` (Tag 0GMT): for any functor `F : D(R) ⥤ D(A)` with a counit `comparison : Q ⋙ F ⟶ (extension of scalars on complexes) ⋙ Q` that makes it a total left derived functor with respect to quasi-isomorphisms, `F` is left adjoint to derived restriction of scalars.
- `derivedExtensionScalarsAdjunction_counit_app`: at a localized complex `Q X`, the counit, preceded by `F` applied to the inverse of the factorization `mapDerivedCategoryFactors`, equals `comparison` at the restricted complex followed by `Q` of the degreewise counit `A ⊗_R X ⟶ X`. `derivedExtensionScalarsAdjunction_counit_app_eq` is the same formula solved for the counit.

The adjunction comes from the degreewise adjunction on complexes by the general criterion that a left derived functor of a left adjoint is left adjoint to a right derived functor of the right adjoint, once each stays derived after postcomposition with the other. For restriction of scalars this holds because it inverts quasi-isomorphisms; for `F` it is `KFlatDerived.isLeftDerivedFunctor_extension_postcomp`, proved from K-flat resolutions, so no extra hypothesis on `F` is needed.

The module docstring also announces formulas for the unit and the invertibility of the comparison on K-flat complexes; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GMT](https://stacks.math.columbia.edu/tag/0GMT) | `derivedExtensionScalarsAdjunction` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/DerivedChangeOfRingsAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_counit_app_eq_of_iso`, `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_unit_app`, `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_unit_app_eq`, `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_unit_app_eq_of_kFlat`, `CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
