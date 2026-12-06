# Good opens in Proj

Module `StacksFrontier.AlgebraicGeometry.GoodOpenClose.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ℕ-graded commutative ring S and d ≥ 0, the ratio locus in Proj S is the union of the standard opens D₊(fg) with f and g homogeneous of degrees e+d and e. `Stacks.AlgebraicGeometry.GoodOpenClose.isGoodOpen_of_le_ratioLocus` shows that on any open U contained there all twists 𝒪(dn) are invertible and the multiplication maps of pairs of such twists restrict to isomorphisms, for all integers n and m. The ratio opens cover U and trivialize each twist; the multiplication maps are bijective on sections over every open inside the ratio locus, checked on stalks. `isGoodOpen_iff_le_whereInvertible` characterizes good opens as the opens contained in `whereInvertible`: good opens lie below the supremum by definition, and the supremum lies in the ratio locus. The goodness of `whereInvertible` itself and the closure of good opens under suprema and under shrinking, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodOpenClose/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 10 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.GoodOpenClose.isGoodOpen_iSup`, `Stacks.AlgebraicGeometry.GoodOpenClose.isGoodOpen_iff_le_whereInvertible_of_pos`, `Stacks.AlgebraicGeometry.GoodOpenClose.isGoodOpen_mono`, `Stacks.AlgebraicGeometry.GoodOpenClose.isGoodOpen_sSup`, `Stacks.AlgebraicGeometry.GoodOpenClose.isGoodOpen_whereInvertible`, `Stacks.AlgebraicGeometry.GoodOpenClose.whereInvertible_eq_iSup_basicOpen_mul_of_pos`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
