# From cohomology classes to derived endomorphisms of a bimodule

Module `StacksFrontier.Algebra.DifferentialGraded.Module.CohomologyEndomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A,B` be differential graded algebras over a commutative ring and `N` a differential graded `(A,B)`-bimodule, in the common universe. The map `DifferentialGraded.Bimodule.leftMultiplication` sends a homogeneous element of `A` to a homogeneous right `B`-linear endomorphism of `N` of the same degree.

The formula `homogeneousMapDifferential_leftMultiplication` identifies the Hom differential of left multiplication by `a` with left multiplication by `d(a)`, by the left action's Leibniz rule on homogeneous components. Thus a degree-`k` cocycle acts by a map `N → N[k]` of differential graded modules (`cocycleAction`). If cocycles differ by a boundary, the difference of their actions is a Hom boundary, so the two maps are equal in the homotopy category by `toHomotopyCategory_map_cocycleAction_eq`.

Hence `cohomologyEndomorphismComparison` is the map `Hᵏ(A) → Hom_{D(B)}(N,N[k])` induced by the left action. The formula `cohomologyEndomorphismComparison_mk` evaluates it on a cocycle class. The target shift is the image of the shifted differential graded module. The map is the one in the hypothesis of Tag 09R9; bijectivity is not asserted.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/CohomologyEndomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
