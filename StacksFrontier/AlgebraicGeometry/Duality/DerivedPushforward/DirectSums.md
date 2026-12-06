# Coproducts and a Brown representability criterion for derived pushforward

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.DirectSums`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be an arbitrary scheme, with D(𝒪_X) at its locally small model, whose morphism universe is the scheme universe. The theorem `isQuasicoherent_sigmaObj` shows that a coproduct of quasi-coherent modules is quasi-coherent. Cohomology commutes with coproducts in the derived category of modules, so `derivedQuasicoherent_isClosedUnderCoproducts` gives closure of the full subcategory with quasi-coherent cohomology. This is Tag 08DT for index types of the scheme universe, and `hasCoproducts_quasiCoherentDerivedCategory` (with the instance `hasColimitsOfShape_discrete_quasiCoherentDerivedCategory`) gives coproducts in that subcategory for such families.

For a morphism f whose derived pushforward preserves quasi-coherent cohomology, `isLeftAdjoint_quasiCoherentDerivedPushforward_of_generator` gives a right adjoint to the restricted pushforward via Brown representability. It assumes that the restricted functor commutes with shifts, is triangulated and preserves coproducts. It also takes a family of compact objects whose shifts detect zero objects by right orthogonality. Neither coproduct preservation by the pushforward nor such a family is constructed by this criterion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/DirectSums.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
