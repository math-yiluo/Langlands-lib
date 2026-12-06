# Division by powers of a nonvanishing section

Module `StacksFrontier.AlgebraicGeometry.SectionRingChartMap.Division`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be invertible, a a homogeneous global section of degree d, and V contained in its nonvanishing open. For `n ≥ 1`, `Stacks.SectionRingChartMap.le_nvOpen_powSec` places V inside the nonvanishing open of `a^n`, since that open is unchanged for positive powers. Multiplication by `(a^n)|_V` therefore trivializes `L^{⊗dn}` on sections over V (`divEquiv`).

`numMap` restricts a global section t of degree dn to V and applies the inverse linear equivalence. The resulting additive map gives the function `t/a^n`, satisfying `(t/a^n) · (a^n)|_V = t|_V` (`numMap_smul_resTop`). The file gives this numerator map without constructing the ring map from the homogeneous localization. The module docstring also announces the uniqueness of the ratio and its compatibility with scalars; these are not in the file.

References: Stacks Project, Tag 01CV, Tag 01CY and Tag 01PZ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingChartMap/Division.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SectionRingChartMap.divEquiv_apply`, `Stacks.SectionRingChartMap.numMap_smul`, `Stacks.SectionRingChartMap.numMap_unique`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
