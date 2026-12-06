# Comparison of perfectness predicates

Module `StacksFrontier.AlgebraicGeometry.Perfect.PerfectApproximation.Comparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space `X` whose space, ring and module universes coincide, and an object `K` of the derived category of `𝒪_X`-modules (for any model `HasDerivedCategory.{d}`), `Stacks.Cohomology.PerfectComplexes.isPerfect_iff_ringedSpace` identifies `IsPerfect K` with `RingedSpace.IsPerfect K`, the definition at an independent module universe. The two predicates are definitionally equal there, and the proof is `Iff.rfl`. The module docstring also announces the comparisons for complexes, for the perfect approximation condition and for approximation by perfect complexes, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/Comparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.PerfectApproximation.approximationByPerfectComplexes_iff`, `AlgebraicGeometry.PerfectApproximation.approximationHolds_iff_hasPerfectApproximation`, `Stacks.Cohomology.PerfectComplexes.isPerfectComplex_iff_ringedSpace`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
