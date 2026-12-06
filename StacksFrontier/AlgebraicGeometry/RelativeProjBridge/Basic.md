# Restriction and localization of graded section rings

Module `StacksFrontier.AlgebraicGeometry.RelativeProjBridge.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf graded algebra, a restriction from V to U gives semilinear maps of each homogeneous piece. These assemble into the graded section-ring restriction `resRingHom`: it takes a homogeneous summand to restriction in that degree, respects composition and identities, and commutes with the structure maps from base sections. This supplies the graded restriction data in Tag 01NN.

For affine U and a function f on U, `isLocalization_strHom` identifies the section ring on D(f) with localization of the section ring on U at the image of f in degree zero. Quasi-coherence of each homogeneous sheaf gives the denominator-clearing and power-annihilation statements for that component. An element of the direct sum has finite support, so one power works for all its nonzero components. These results give the existence and equality clauses for localization.

`toGradedAlgebra` packages these constructions as the affine-chart graded-algebra input for relative Proj.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NN](https://stacks.math.columbia.edu/tag/01NN) | `resRingHom` | graded rings of local sections |
| [01NN](https://stacks.math.columbia.edu/tag/01NN) | `resRingHom_of` | graded rings of local sections |
| [01NN](https://stacks.math.columbia.edu/tag/01NN) | `resRingHom_id` | graded rings of local sections |
| [01NN](https://stacks.math.columbia.edu/tag/01NN) | `resRingHom_comp` | graded rings of local sections |
| [01NN](https://stacks.math.columbia.edu/tag/01NN) | `resRingHom_strHom` | graded rings of local sections |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.2.1 | `isLocalization_strHom` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjBridge/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.res_toRingHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
