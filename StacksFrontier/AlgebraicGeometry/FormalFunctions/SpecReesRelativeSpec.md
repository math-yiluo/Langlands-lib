# The Rees algebra sheaf on an affine base

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.SpecReesRelativeSpec`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be an ideal of a commutative ring A, B its Rees algebra and B̃ = ⨁ₙ Ĩⁿ the Rees algebra sheaf of the ideal sheaf Ĩ on Spec A (`specReesAlgebraSheaf`). The file identifies B̃ with the direct image of the structure sheaf along Spec B ⟶ Spec A.

- `reesAlgebraCongr`: a ring isomorphism e : R ≃+* R' with J = e(I) induces an isomorphism of Rees algebras, applying e to the coefficients (`mem_reesAlgebra_map_iff`); it respects the structure maps (`reesAlgebraCongr_algebraMap`).
- `AlgebraSheaf.isoOfSectionsIso` and `AlgebraSheaf.isoOfSectionsRingEquiv`: on an affine scheme, an isomorphism of global sections of two quasi-coherent algebra sheaves compatible with their structure maps comes from an isomorphism of the algebra sheaves.
- `specReesSectionsEquiv`: the Rees algebra of I is isomorphic to Γ(Spec A, B̃), compatibly with the maps from A (`specReesSectionsEquiv_algebraMap`). It transports along Γ(Spec A, 𝒪) ≅ A (`specTopEquiv`, `specIdealSheaf_ideal_top`).
- `specReesAlgebraSheafIso`: B̃ is isomorphic to the direct image of the structure algebra of Spec B, obtained from the previous criterion and the ring isomorphism `specReesPushforwardSectionsEquiv` of global sections.

The module docstring also announces an isomorphism of the relative spectrum of B̃ with Spec B over Spec A, the identification of Spec(B) ×_{Spec A} X with a relative spectrum over X, a closed immersion from the relative spectrum of the Rees algebra of I·𝒪_X, and a consequence for Tag 02O8; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/SpecReesRelativeSpec.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 13 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.FormalFunctions.isClosedImmersion_reesRelativeSpecToPullback`, `Stacks.Cohomology.FormalFunctions.isCohomologyReesFiniteOfGradedModule_of_algebraPullbackHom`, `Stacks.Cohomology.FormalFunctions.reesBaseChangeRelativeSpecIso`, `Stacks.Cohomology.FormalFunctions.reesRelativeSpecToPullback`, `Stacks.Cohomology.FormalFunctions.specReesRelativeSpecIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
