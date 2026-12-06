# Nonvanishing charts and ratios for pulled-back coordinates

Module `StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.CoordinateCharts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a graded ring generated in degree one over A₀ and α : X → Proj A. The lemma `mem_nonvanishingLocus_coordSection_iff` identifies nonvanishing of the pulled-back degree-one section from y with membership of α(x) in D₊(y). It uses the locus formula on Proj and its compatibility with pullback.

An isomorphism from the pulled-back twist to an invertible L gives `preimage_basicOpen_eq_nvCover`: α⁻¹(D₊(y_i)) is the nonvanishing open of the transported section s_i (the inclusion alone is `preimage_basicOpen_le_nvCover`). If the opens α⁻¹(D₊(y_i)) cover X the sections generate every stalk (`generatesStalks_coordFamily`). On any subopen of the i-th chart, `resO_ratio_eq_pullbackAwayCoord_of_le_preimage` identifies the ratio s_k/s_i with the pullback of y_k/y_i.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VeryAmpleAffineBase/CoordinateCharts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.CoordinateDictionary.mem_nonvanishingLocus_coordSection`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
