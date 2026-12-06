# Positive-degree basic opens in Proj

Module `StacksFrontier.AlgebraicGeometry.SectionRingProjImmersion.ProjBasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `ℕ`-graded commutative ring R, the opens `D₊(s)` with s homogeneous of positive degree cover `Proj R` (`Stacks.AlgebraicGeometry.ProjBasis.iSup_basicOpen_pos_eq_top`). They form a basis: every point of an open W belongs to such an open contained in W (`exists_pos_basicOpen_le`).

Positive-degree homogeneous elements generate the irrelevant ideal, giving the cover. Refine a basic open around the point first to one of its homogeneous components h, then intersect with a positive-degree basic open `D₊(b)` containing the point. The intersection is `D₊(hb)`, and hb has positive degree.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.3.4 | `exists_pos_basicOpen_le` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingProjImmersion/ProjBasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
