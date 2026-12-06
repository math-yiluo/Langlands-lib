# Descending solvability through a prior blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformProblem.Successive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let D be a strict-transform problem with distinguished open U, and C a centre on the base whose closed immersion is of finite presentation and whose support is disjoint from U. `isSolvable_of_transform` proves that if the transformed problem after blowing up C is solvable, then D is solvable. A centre Z solving the transformed problem is amalgamated with C by `Stacks.Blowup.exists_centre_of_successive` (with `secondCentreFactorization`) into one admissible centre K on the base, with support Supp C ∪ b(Supp Z) and with blowup isomorphic over the base to the two-step blowup. `exists_strictTransformBlowUpModule_iso_comp` (Tag 080I) identifies the iterated strict transform of (f, F) with its strict transform in K, and the invariance of P under isomorphisms of pairs transports the solution.

The module docstring also announces solvability in a prescribed number of stages and the full successive reduction of Tag 080Y; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformProblem/Successive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.StrictTransformProblem.IsSolvableIn`, `AlgebraicGeometry.StrictTransformProblem.isSolvableIn_succ`, `AlgebraicGeometry.StrictTransformProblem.isSolvableIn_zero`, `AlgebraicGeometry.StrictTransformProblem.isSolvable_of_isSolvableIn`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
