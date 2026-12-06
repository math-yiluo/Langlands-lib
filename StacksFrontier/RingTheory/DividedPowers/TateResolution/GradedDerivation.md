# Degree-lowering graded derivations

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.GradedDerivation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The predicate `IsGradedDerivation` records an R-linear operator vanishing on degree zero, lowering positive degree by one and satisfying the signed Leibniz law d(xy) = d(x)y + (−1)ⁱ x d(y) for x of degree i and y homogeneous: the axioms of `IsDifferentialGradedAlgebra` without d ∘ d = 0. A differential graded algebra gives such a derivation (the instance `IsDifferentialGradedAlgebra.toIsGradedDerivation`). Conversely, `IsGradedDerivation.of_d_sq_zero` reinstates the differential graded algebra condition when square-zero is supplied. The distinction permits degree-lowering lifts without assuming that they are differentials.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/GradedDerivation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
