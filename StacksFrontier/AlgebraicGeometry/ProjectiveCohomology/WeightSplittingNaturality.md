# Restriction of twist sections as localization maps

Module `StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.WeightSplittingNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For positive-degree homogeneous f and g with D₊(g) contained in D₊(f), `standardOpenEquivTwist_map_homOfLE` shows that restriction of sections of 𝒪(d) is the induced degree-zero localization map under the standard-open comparison. `coe_sectionsTwistEquivAwayGrading_map_homOfLE` gives the same comparison when the sections are viewed in the degree-d pieces of the full localizations.

The proof writes a section using the standard-open equivalence and compares its restricted local fraction on the smaller open. The fraction lemma `pow_smul_mk_pow` also records that multiplying a fraction with denominator Fᵐ by Fᵐ gives the corresponding numerator over one. The module docstring also announces the polynomial-ring form for intersections of coordinate charts, its comparison with `chartTransition` and the preservation of Laurent weights; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/WeightSplittingNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveCohomology.basicOpen_prod_X_le`, `Stacks.ProjectiveCohomology.coe_sectionsTwistProdXEquivWeightSpan_map_homOfLE`, `Stacks.ProjectiveCohomology.coe_sectionsTwistProdXEquiv_map_homOfLE`, `Stacks.ProjectiveCohomology.eq_chartTransition_of_algebraMap`, `Stacks.ProjectiveCohomology.localizedMap_eq_chartTransition`, `Stacks.ProjectiveCohomology.mem_chartWeight_sectionsTwistProdXEquiv_map_homOfLE`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
