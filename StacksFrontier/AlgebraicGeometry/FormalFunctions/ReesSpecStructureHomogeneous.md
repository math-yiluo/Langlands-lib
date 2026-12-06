# The Rees structural map on homogeneous scalars

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.ReesSpecStructureHomogeneous`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X over Spec A and an ideal I, the relative spectrum of the Rees algebra sheaf of the extended ideal maps to Spec of the ring Rees algebra of I. `specAlgebraRingHom_reesSpecStructure_reesGrading` calculates the induced structural ring map on a homogeneous degree-k element. It is the scalar given by the section of the k-th power of the extended ideal whose ambient coefficient is the pullback of the original coefficient. That section is included in the ungraded algebra and identified with a function on the relative spectrum.

The proof evaluates, factor by factor, the presentation of the global-sections map as a composite (`appTop_reesSpecStructure`): `specReesAlgebraSheafIso_inv_right_app_top` computes the first factor at `⊤` as the ring isomorphism `specReesSectionsEquiv`; the unit of the algebra pullback adjunction followed by the Rees comparison map is computed on a homogeneous element; and `ringSectionToGamma_baseRingToSections_top` identifies the two spellings of the function on X attached to an element of A. The result is the scalar identification needed for the Rees-linearity of the cohomology comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesSpecStructureHomogeneous.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
