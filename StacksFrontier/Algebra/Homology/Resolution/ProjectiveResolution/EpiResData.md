# Data and descending recursion for projective resolutions

Module `StacksFrontier.Algebra.Homology.Resolution.ProjectiveResolution.EpiResData`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category, `ProjectiveResolutionLemma.single₀ A` puts `A` in degree zero of an integer-indexed cochain complex. `isoSingleOfConc` identifies a complex with this one when its other terms vanish and its degree-zero term is isomorphic to `A`. `ProjectiveResolutionComplex K a` packages a complex of projectives that vanishes above `a` with a quasi-isomorphism to `K`.

## The resolution data

`EpiResData K a` gives projective objects `Pⁿ` vanishing above `a`, square-zero differentials, and epimorphisms `Pⁿ ⟶ Kⁿ` commuting with the differentials. It also gives kernels of the differentials that map epimorphically to the cycles of `K`, and an epimorphism from `Pⁿ` to the pullback of the next cycle comparison and the map from `Kⁿ` to the next cycles. The pullback condition is stronger than degreewise surjectivity.

With enough projectives, `ExistsEpiResDataAux.step` covers the pullback of the next cycle comparison and `Kᵐ ⟶ Zᵐ⁺¹(K)` by a projective object. The projections give the augmentation and the differential in degree `m`. The new cycle comparison is epi by pulling back along the map from the cycles of `K`. The state `St` remembers the next terms so that the differentials agree between consecutive steps. For `K` strictly bounded above by `a`, `tw` starts with the zero state above `a` and runs this recursion down through all degrees. The resulting families and identities, including `epiToPb_fun`, supply the fields of the resolution data. The companion module assembles the families into the data and proves that the resulting map is a quasi-isomorphism.

The module docstring also announces projective resolutions of objects, part (1) of Tag 0646; the file does not contain them.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Fonctions_L 1.11 | `single₀` | degree 0 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Resolution/ProjectiveResolution/EpiResData.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 96 declarations of the source file 93 are kept. The 3 left out are not needed by the results for which the extract is made: `ProjectiveResolutionLemma.lift_to_pullback`, `ProjectiveResolutionLemma.lift_to_pullback'`, `ProjectiveResolutionLemma.statement1`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
