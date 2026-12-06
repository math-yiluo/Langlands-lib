# Derived sheaf Hom with exact support as a right adjoint

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.ExactSupportDerived`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed quotient morphism i : Z ⟶ X of ringed spaces, with derived categories at `HasDerivedCategory.standard`, `derivedSheafHomExactSupport` is the total right derived functor of sheaf Hom with exact support, D(𝒪_X) ⥤ D(𝒪_Z), and `derivedSheafHomExactSupportComparison` its comparison map. The underived functor is additive as a right adjoint, and complexes of sheaves of modules admit K-injective replacements, supplying the pointwise derivation.

`preservesFiniteColimits_modulePushforward` gives right exactness of i_* using the closed embedding; left exactness holds for any pushforward. `derivedModulePushforwardSheafHomExactSupportAdjunction` applies `derivedAdjunction` to the underived adjunction, making the functor induced by i_* on derived categories left adjoint to derived sheaf Hom with exact support.

The module docstring also announces descriptions of the unit and counit of this adjunction; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A76](https://stacks.math.columbia.edu/tag/0A76) | `derivedModulePushforwardSheafHomExactSupportAdjunction` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportDerived.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.derivedModulePushforwardSheafHomExactSupportAdjunction_counit_app`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.derivedModulePushforwardSheafHomExactSupportAdjunction_unit_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
