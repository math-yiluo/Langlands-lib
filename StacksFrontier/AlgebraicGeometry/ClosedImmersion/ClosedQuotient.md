# A closed immersion as a closed quotient of ringed spaces

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.ClosedQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion of schemes i : Z → X, `closedQuotientOfClosedImmersion` bundles the underlying ringed-space morphism as a closed quotient. The data are the closed embedding on spaces and local surjectivity of the structure-sheaf map. It applies the corresponding consequences of the scheme closed-immersion hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/ClosedQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
