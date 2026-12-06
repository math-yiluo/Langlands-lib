# Homogeneous sections in the Rees pullback comparison

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.ReesComapHomogeneousSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Transport of a Rees algebra along a ring isomorphism respects the grading: a degree-k homogeneous element is carried to the element with the transported coefficient in the k-th power of the transported ideal. On an affine open the section-ring identification sends this element to the inclusion of its section in the k-th piece.

Over Spec A, `specReesSection` represents a homogeneous element as a section of the corresponding ideal-sheaf power with a specified ambient coefficient. The theorem `reesComapSections_specReesSectionsEquiv` then evaluates the comparison on that element: it is the inclusion of the section obtained from the map on the k-th piece. This describes the target section but does not assert the comparison is invertible.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesComapHomogeneousSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
