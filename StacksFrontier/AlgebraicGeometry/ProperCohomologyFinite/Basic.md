# Affine-base comparison of cohomology and coherent higher direct images

Module `StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S be quasi-compact and quasi-separated with S affine, and F quasi-coherent. `cohomologyIsoSectionsRightDerived` identifies Hⁿ(X, F) with Γ(S, Rⁿf_*F) as a Γ(S, 𝒪_S)-module, using f^♯ for the action on the left. `moduleFinite_cohomology_of_isCoherent` deduces finiteness when Rⁿf_*F is coherent, since a quasi-coherent finite-type module on an affine scheme has finite sections. `isCoherent_of_moduleFinite_cohomology` gives the converse when S is locally Noetherian: Rⁿf_*F is quasi-coherent, and finiteness of its affine sections gives finite type and hence coherence.

`moduleFinite_compHom_of_surjective` preserves finiteness under restriction of scalars along a surjective ring map. `cohomologyOverField_eq_restrictScalars_appTop` spells out the coefficient action for a map to Spec k through the affine global-section ring isomorphism. The comparison needs no properness assumption. The module docstring also announces the case of a finite morphism, the reduction of Tag 02O5 to finite type, and finite-dimensionality results over a field; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCohomologyFinite/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 5 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isCoherent_rightDerived`, `AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isFinite`, `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_forall_isCoherent`, `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_forall_isFiniteType`, `Stacks.AlgebraicGeometry.ProperCohomologyFinite.isCoherent_rightDerived_of_isFiniteType`, `Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_cohomology_iff_isCoherent`, `Stacks.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_cohomology_of_isFinite`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
