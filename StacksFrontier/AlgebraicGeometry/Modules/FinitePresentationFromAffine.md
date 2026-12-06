# Finite presentation under restriction and on affine sections

Module `StacksFrontier.AlgebraicGeometry.Modules.FinitePresentationFromAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isFinitePresentation_restrict` shows that finite presentation of a sheaf of modules passes to restriction along an open immersion, by the pullback result and the comparison of restriction with pullback. For a quasi-coherent F and an affine open U, `finitePresentation_sections_of_restrict` deduces finite presentation of Γ(F,U) over Γ(X,U) from finite presentation of F restricted to U. Read the restriction on the spectrum of its section ring and use the finite-presentation comparison for associated sheaves. The converse and the gluing criterion over an affine cover are not results of this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/FinitePresentationFromAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FinitePresentationLocal.exists_isFinite_presentation_over`, `Stacks.AlgebraicGeometry.FinitePresentationLocal.exists_isFinite_presentation_restrict`, `Stacks.AlgebraicGeometry.FinitePresentationLocal.exists_isFinite_presentation_tilde`, `Stacks.AlgebraicGeometry.FinitePresentationLocal.isFinitePresentation_of_affineCover`, `Stacks.AlgebraicGeometry.FinitePresentationLocal.isFinitePresentation_of_affineCover_restrict`, `Stacks.AlgebraicGeometry.FinitePresentationLocal.isFinitePresentation_of_presentations`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
