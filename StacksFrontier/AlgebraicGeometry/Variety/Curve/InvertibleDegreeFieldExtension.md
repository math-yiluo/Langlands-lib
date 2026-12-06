# Invariance of line-bundle degree under field extension

Module `StacksFrontier.AlgebraicGeometry.Variety.Curve.InvertibleDegreeFieldExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k′/k be a field extension and X proper over k of topological Krull dimension at most one. For an invertible module L, `invertibleCurveDegree_baseChange_field` proves that its degree over k equals the degree over k′ of its pullback along any cartesian square giving X_{k′}; this is the invertible case of Stacks Tag 0B59. Properness and invertibility persist, and the dimension comparison supplies the dimension bound on X_{k′}.

Flat field base change identifies the dimensions over the respective fields of corresponding cohomology groups, for L and for the structure sheaf. Comparing each term of the two alternating sums gives the degree identity. `invertibleCurveDegree_baseChange_field_pullback` specializes to the chosen categorical pullback. The statement does not require geometric integrality or a finite field extension.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Curve/InvertibleDegreeFieldExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
