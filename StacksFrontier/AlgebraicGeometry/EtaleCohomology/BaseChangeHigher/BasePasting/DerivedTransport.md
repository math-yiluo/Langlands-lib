# Transport of derived comparisons through isomorphisms

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BasePasting.DerivedTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Consider additive functors between abelian categories with enough injectives, a transformation τ₁ : F ⋙ G₁ ⟶ G₁' ⋙ F', and isomorphisms α : G ≅ G₁ and β : G' ≅ G₁', where G and G₁ are exact (G' and G₁' need only be additive). `derived_transport` says that the bounded-below derived comparison (the imported `derived`, taken with the unit isomorphism of the exact functor) of the transported transformation F ⋙ G ⟶ G' ⋙ F', which is α, then τ₁, then β⁻¹, equals the derived comparison of τ₁ preceded by the right derived isomorphism of α and followed by RF' applied to the right derived isomorphism of β⁻¹.

`unit_comp_rightDerivedFunctorPlusNatIso_hom` and `unit_comp_rightDerivedFunctorPlusNatIso_inv` describe the right derived isomorphism of α through the derived-functor units; for exact G and G₁, `rightDerivedFunctorPlusNatIso_hom_app_exactUnitIso_inv` reads it degreewise. With the degreewise statement `mapPlus_transport` and the chase shape `transportAux` they give `derived_transport_app`, the equality after precomposition with `compUnit`, and the universal property of the right derived functor gives equality. Nothing here proves a comparison invertible. The statements are at the standard derived-category model, set as a local instance.

The categorical lemmas `mate_eq_mateEquiv_symm` and `mateEquiv_whisker` identify the imported `mate` of a square of adjunctions with the inverse of Mathlib's `mateEquiv`, and show that `mateEquiv` commutes with whiskering the two vertical functors.

One of the chase shapes that the module docstring mentions is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeHigher/BasePasting/DerivedTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.BaseChange.cancelIsos`, `Stacks.Cohomology.BaseChange.conjugateEquiv_leftAdjointCompIso_hom`, `Stacks.Cohomology.BaseChange.pentagonChase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
