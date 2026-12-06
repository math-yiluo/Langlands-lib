# Invertible twists from a degree-one cover of Proj

Module `StacksFrontier.AlgebraicGeometry.ProjTwistDegreeOneCover.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DegreeOneCover` says that the standard opens D₊(f) of degree-one elements cover Proj. Each of these opens lies in the degree-one ratio locus, so `ratioLocus_one_eq_top` identifies that locus with the whole scheme (the covering criterion `ProjShared.ratioLocus_eq_top_of_iSup_basicOpen_eq_top` at d = 1).

`isInvertible_twistingSheaf` concludes that every integral twist is invertible under this covering hypothesis, by the library's invertibility criterion on a ratio locus equal to all of Proj, applied at d = 1. It does not require the stronger condition that the graded ring be generated as an algebra by degree one over degree zero.

The module docstring also announces that the multiplication maps between twists (Equations 01MO and 03GJ) and the comparison of Equation 01MQ are isomorphisms, and that 𝒪(1)^{⊗ n} ≅ 𝒪(n); these results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01MT](https://stacks.math.columbia.edu/tag/01MT) | `isInvertible_twistingSheaf` | the sheaves 𝒪_X(n) are invertible |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.2.5 | `isInvertible_twistingSheaf` | Second assertion |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistDegreeOneCover/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 3 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isEquivalence_twistRight`, `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf`, `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isIso_moduleTwistMap`, `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isIso_moduleTwistMap_of_ratioLocus_eq_top`, `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isIso_twistMultiplicationMap`, `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isIso_twistSheafMultiplicationMap`, `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.moduleTwistIso`, `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf`, `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMulIso`, `Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 6 others belong to declarations left out.
