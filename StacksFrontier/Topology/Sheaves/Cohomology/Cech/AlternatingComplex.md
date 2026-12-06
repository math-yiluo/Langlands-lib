# The alternating Čech complex

Module `StacksFrontier.Topology.Sheaves.Cohomology.Cech.AlternatingComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family of opens U : I → Opens X of a topological space and a presheaf of abelian groups ℱ on X, the file turns the cochain groups and differentials of `CechCochains` into cochain complexes of abelian groups indexed by ℕ.

`cechComplex U ℱ` has the group of all Čech cochains `Cochain U ℱ p` in degree p and differential `cechD`. `alternatingCechComplex U ℱ` has `alternatingSubgroup U ℱ p` in degree p, and its differential `alternatingCechDifferential` is the restriction of `cechD`, which preserves alternating cochains; `alternatingCechDifferential_comp` proves d ∘ d = 0. The lemmas `cechComplex_d` and `alternatingCechComplex_d` compute the differential from degree p to degree p + 1. `alternatingCechInclusion` is the morphism of complexes from the alternating complex to the full one that is the inclusion of the subgroup in each degree.

`cechComplexInter_eq` states that the intersection of the opens of a tuple, formed as a categorical product in the Čech complex of `StacksFrontier.CategoryTheory.Sites.CechComplex`, equals the infimum `CechCochains.inter`.

The family need not be a covering, and X, I and the coefficients live in independent universes.

The module docstring also announces a comparison of `cechComplex` with Mathlib's `CategoryTheory.cechComplexFunctor` and descriptions of the terms and components, which the file does not contain beyond `cechComplexInter_eq`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01FH](https://stacks.math.columbia.edu/tag/01FH) | `alternatingCechComplex` |  |
| [01FH](https://stacks.math.columbia.edu/tag/01FH) | `alternatingCechInclusion` | the canonical inclusion |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.1.2 | `alternatingCechComplex` | alternating Čech complex |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Cech/AlternatingComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 8 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Cech.alternatingCechComplex_X`, `Stacks.Cech.alternatingCechInclusion_f`, `Stacks.Cech.cechComplexObjIso`, `Stacks.Cech.cechComplexObjIso_hom_comp_cechπ`, `Stacks.Cech.cechComplex_X`, `Stacks.Cech.cechIntersectionIso`, `Stacks.Cech.cechπ`, `Stacks.Cech.isLimitCechFan`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
