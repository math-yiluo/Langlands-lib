# Two positions of the triangle isomorphism criterion

Module `StacksFrontier.Homology.Devissage.CompactGeneratedNatTransPositions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let \(F,G:D\to D'\) be exact functors of pretriangulated categories and \(\tau:F\to G\) commute with integer shifts. For a distinguished triangle \(T\), `isIso_app_obj₂` shows \(\tau_{T_2}\) is invertible if \(\tau_{T_1},\tau_{T_3}\) are; `isIso_app_obj₁` gives the first-vertex conclusion from the other two. Apply the third-vertex criterion after inverse rotation or rotation, using shift compatibility to transfer invertibility between an object and its shift.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Devissage/CompactGeneratedNatTransPositions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
