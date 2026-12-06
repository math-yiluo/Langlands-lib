# Density of the map to the section-ring Proj

Module `StacksFrontier.AlgebraicGeometry.SectionRingProjQuasiCompact.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be quasi-compact and L invertible, and assume the nonvanishing opens of positive-degree global sections of powers of L cover X. The lemma `exists_common_degree_affine_subcover` shrinks to a finite affine subcover and replaces the sections by powers to obtain a common degree divisible by any given positive integer. No ampleness assumption is used.

A section a of positive degree with `X_a = ∅` is nilpotent in the section ring by `exists_pow_eq_zero_of_nvOpen_eq_bot`, using the finite-cover annihilator lemma. Hence the corresponding basic open of Proj is empty (`projBasicOpen_eq_bot_of_nvOpen_eq_bot`). By `denseRange_projHomOfCovers` the canonical map to the section-ring Proj has dense image: a basic open disjoint from the image would pull back to an empty nonvanishing open and therefore be empty itself. Density is not surjectivity. The module docstring also announces that this map is quasi-compact; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Q0](https://stacks.math.columbia.edu/tag/01Q0) | `denseRange_projHomOfCovers` | the canonical morphism of 01PZ has dense image, under (a) the X_s cover X and (b) X quasi-compact |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingProjQuasiCompact/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SectionRingProjQuasiCompact.quasiCompact_projHomOfCovers`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
