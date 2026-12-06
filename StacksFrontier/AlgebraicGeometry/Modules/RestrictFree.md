# Restriction of free sheaves of modules

Module `StacksFrontier.AlgebraicGeometry.Modules.RestrictFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`freeIsoOfUnitIso` identifies G(𝒪₁^(I)) with 𝒪₂^(I) for a functor G of sheaf-module categories with an isomorphism G(𝒪₁) ≅ 𝒪₂ and preserving coproducts of shape I; the sheafification hypotheses supply the free objects and their coproduct description. The isomorphism compares the coproduct of the images of the units with the coproduct of the target units. For an open immersion j : X ⟶ Y, `restrictFunctorObjFree` applies this to restriction of modules, using preservation of those coproducts and the identification of the restricted unit with the unit on X. The index type is unchanged.

The pointwise finite local freeness result and the other preservation statements that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/RestrictFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_isFiniteLocallyFree`, `AlgebraicGeometry.Scheme.Modules.overEquivFunctorObjFree`, `AlgebraicGeometry.Scheme.Modules.restrictFreeOfLE`, `Stacks.Sheaves.RingedPoint.restrictScalarsObjFreeIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
