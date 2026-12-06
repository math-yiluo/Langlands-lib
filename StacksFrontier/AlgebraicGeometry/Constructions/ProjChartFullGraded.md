# Proj chart morphisms from graded sections

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartFullGraded`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ℕ-graded ring A (grading by an `AddSubgroupClass`) and a module sheaf L on a scheme T in the same universe, `GradedSections` assigns additive maps from Aₙ to the global sections of the n-th tensor power of L that respect products of homogeneous elements. The datum has no unit-preservation field. For invertible L, `coveringOpen` is the union of nonvanishing opens of positive-degree images. If f has degree e, on an open V where its section is nonvanishing, `homogeneousRatios` sends x/f^n to the ratio of the images of x and f^n. The additivity holds since each component is restriction followed by the inverse trivialization by the denominator, the multiplication rule comes from `ratioOf_mul`, and `f/f` goes to 1 by `ratioOf_eq_one`; the unit rule uses the ratio of the degree-zero section ψ(1) to itself, which is defined on V by the nonvanishing lemma for powers. With `e > 0` this defines `chart` into D₊(f) and `chartToProj` into Proj, with image in D₊(f).

When the images of two positive-degree elements f and g are both nonvanishing on V, `chartToProj_eq` identifies their chart morphisms there. Comparison with the chart of fg multiplies numerator and denominator by the same power of the other element, which cancels in the section ratio (`ratioOf_mul_cancel`); this gives `lift_comp_awayMap_left` and `lift_comp_awayMap_right`, and the charts then agree through `Proj.awayι`. The docstring's claim that the charts cover the union of the nonvanishing opens is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartFullGraded.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 32 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.exists_mem_nonvanishingOpenAt_of_mem_coveringOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
