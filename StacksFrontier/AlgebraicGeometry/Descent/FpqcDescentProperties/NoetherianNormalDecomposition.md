# A connected normal Noetherian scheme is irreducible

Module `StacksFrontier.AlgebraicGeometry.Descent.FpqcDescentProperties.NoetherianNormalDecomposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A connected coproduct of integral schemes is irreducible by `irreducibleSpace_coproduct_of_connectedSpace`: its space is the disjoint union, connectedness forces all points into one summand, and integrality makes each summand nonempty. Hence only one summand occurs. A Noetherian normal scheme is a finite disjoint union of integral normal schemes; applying the coproduct statement and transporting across this isomorphism gives `irreducibleSpace_of_isNormal_of_connectedSpace` for a connected one.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/FpqcDescentProperties/NoetherianNormalDecomposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
