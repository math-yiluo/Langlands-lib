# Graded pieces of localized rings and sections of twists

Module `StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.TwistSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homogeneous f of degree k, `awayGrading` describes the degree-d additive subgroup of the localization away from f, consisting of fractions a/fᵐ with numerator in integer degree d+mk. `mem_degreeZeroLocalization_twistGrading_iff` identifies this subgroup with the degree-zero part in the grading shifted by d. The proof compares homogeneous fraction representations, using clearing of powers of f and treating the nilpotent case by vanishing of the localization.

When k>0, `sectionsTwistEquivAwayGrading` identifies, as additive groups, the sections of 𝒪(d) over D₊(f) with that localized degree-d subgroup. It composes the standard-open comparison for graded modules with the preceding identification; `coe_sectionsTwistEquivAwayGrading` records that its underlying map is that of the `A₍f₎`-linear standard-open equivalence. The file also identifies the intersection of a nonempty tuple of standard variable opens with the open at their product. The localized subgroups are supplied here without an assertion that they form a direct-sum decomposition.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.2.1 | `awayGradingAddSubgroup` |  |
| EGA | II 2.2.7 | `awayGradingAddSubgroup` | partial, special case |
| EGA | II 8.2.1 | `awayGradingAddSubgroup` | special case |
| EGA | II 2.2.1 | `awayGrading` |  |
| EGA | II 8.2.1 | `awayGrading` | special case |
| EGA | II 8.2.7 | `mem_degreeZeroLocalization_twistGrading_iff` | partial |
| EGA | II 8.2.9 | `mem_degreeZeroLocalization_twistGrading_iff` | partial |
| EGA | II 2.3.3 | `iInf_projectiveSpectrum_basicOpen_X` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/TwistSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 10 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveCohomology.awayGradingDecomposition`, `Stacks.ProjectiveCohomology.coe_degreeZeroLocalization_twistGrading`, `Stacks.ProjectiveCohomology.eq_zero_of_sum_integerGrading_eq_zero`, `Stacks.ProjectiveCohomology.iSupIndep_awayGrading`, `Stacks.ProjectiveCohomology.iSup_awayGrading_eq_top`, `Stacks.ProjectiveCohomology.mem_awayGrading`, `Stacks.ProjectiveCohomology.mk_add_mk_same`, `Stacks.ProjectiveCohomology.mk_pow_eq_zero_iff`, `Stacks.ProjectiveCohomology.mk_sum`, `Stacks.ProjectiveCohomology.sectionsTwistProdXEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
