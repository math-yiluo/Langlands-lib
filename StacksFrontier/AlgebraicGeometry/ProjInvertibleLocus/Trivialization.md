# Trivializing twists by ratios of homogeneous elements

Module `StacksFrontier.AlgebraicGeometry.ProjInvertibleLocus.Trivialization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let p and q be homogeneous elements of degrees e+d and e. For any integer n and any c with n·d = c, `ratioOverIsoUnit` identifies the restriction of the twist 𝒪(c) to the restricted site `Over D₊(pq)` of the standard open with the structure sheaf there. The generating section is (p/q)ⁿ: at every point of the open both p and q are invertible in the localization at the homogeneous prime's complement, so negative powers are allowed.

`ratioEquiv` expresses the isomorphism on sections over every smaller open. Multiplying by the ratio shifts the difference of numerator and denominator degrees by nd; dividing the local homogeneous fractions representing a section by this same ratio gives fractions of degree zero. So multiplication by the ratio is bijective (`bijective_ratioHom`). These bijections commute with restriction by definition, so `unitOverIsoRatio` assembles them into an isomorphism of presheaves of modules, which `ratioOverIsoUnit` lifts to sheaves and inverts.

Stacks Project, Tag 01MU, Tag 01MS and Tag 01CS.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 8.14.7 | `ratioOverIsoUnit` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjInvertibleLocus/Trivialization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
