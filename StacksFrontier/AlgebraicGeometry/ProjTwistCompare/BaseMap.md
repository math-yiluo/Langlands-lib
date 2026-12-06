# Prime contraction and localization maps on Proj

Module `StacksFrontier.AlgebraicGeometry.ProjTwistCompare.BaseMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded homomorphism ψ from A to B, this file computes the image of a point y in the domain U(ψ) of the induced Proj map and constructs the comparison maps between the localizations at y and its image x.

The theorem `notMem_mapHom_base_iff` says that a homogeneous f of any degree lies outside the prime at x exactly when ψ(f) lies outside the prime at y. The theorem `mapHom_base_asHomogeneousIdeal` identifies the prime at x with the contraction of the prime at y. The grading lemmas show that ψ preserves the extension of the grading by zero in negative degrees and every shift of it.

For explicit points x and y with the contraction equality `h`, `homogeneousFibreMap` compares the degree-zero localizations for the structure sheaves and `fibreMap` compares the ordinary prime localizations in which twist sections take their values. The lemma `fibreMap_mk` sends a/s to ψ(a)/ψ(s), and `val_homogeneousFibreMap` shows that the comparisons agree in the ordinary localization.

The point formula starts with the inverse-image identity for positive-degree standard opens. A positive-degree element whose image avoids the prime at y exists by membership in U(ψ). Multiplying by this element extends the membership test to degree zero, and homogeneity then gives equality of ideals.

The rings are ℕ-graded and share one universe. The statements cover the pointwise and localization formulas underlying Tag 01MY part (2).

The reference is Stacks Project Tag 01MY.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.8.1 | `mapHom_base_asHomogeneousIdeal` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistCompare/BaseMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistCompare.mapHom_base_eq`, `Stacks.AlgebraicGeometry.ProjTwistCompare.mapHom_base_toIdeal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
