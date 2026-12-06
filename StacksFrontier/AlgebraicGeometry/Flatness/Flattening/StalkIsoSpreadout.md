# Spreading an isomorphism from a residue field or a stalk

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.StalkIsoSpreadout`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a sheaf map is invertible on an open, `isIso_pullback_map_of_range_le` makes its pullback invertible along any morphism factoring through that open by range containment. `isIso_stalk_of_isIso_residuePullback` shows that a map is invertible on stalks at x, when both stalks are finite free, if its pullback to the residue field is invertible, with finite type of the target sheaf assumed. Nakayama gives surjectivity, and equality of the ranks gives invertibility.

With finite type of the source and finite presentation of the target on an open V, `exists_isIso_pullback_open_of_stalk_isIso_on_open` spreads invertibility at a point of V to an open neighbourhood. The proof first shrinks using the support of the cokernel to obtain surjectivity, then shrinks away from the support of the kernel, using finite presentation of the target.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/StalkIsoSpreadout.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
