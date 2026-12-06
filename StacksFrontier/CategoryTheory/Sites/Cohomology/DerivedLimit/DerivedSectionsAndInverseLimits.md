# Milnor short exact sequences for derived sections

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.DerivedSectionsAndInverseLimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_milnor_shortExact_of_rightDerived`: let F be an additive functor from a Grothendieck abelian category that preserves countable products, into an abelian category with exact countable products, and RF a right derived functor of F. For a tower `(Kₙ)` in the derived category with derived limit L, given by a distinguished triangle `L ⟶ ∏ Kₙ ⟶ ∏ Kₙ` with the difference map, RF carries it to the corresponding triangle for `(RF Kₙ)` (Tag 08U1), and its cohomology gives the Milnor short exact sequence `0 ⟶ coker(d) ⟶ Hᵐ(RF L) ⟶ lim Hᵐ(RF Kₙ) ⟶ 0`, where d is the difference map on `∏ Hᵐ⁻¹(RF Kₙ)`, so its cokernel is the lim¹ term. Both maps of the sequence are characterized.

`exists_shortExact_limOne_cohomology_derivedSections` (Tag 0D6K) is the case of derived sections over an object U of a ringed site, with values in abelian groups, assuming the sheaves of modules form a Grothendieck abelian category.

The module docstring also announces that derived sections over an object commute with derived limits as a separate statement, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0D6K](https://stacks.math.columbia.edu/tag/0D6K) | `exists_shortExact_limOne_cohomology_derivedSections` | short exact sequence over an object |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/DerivedSectionsAndInverseLimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedSectionsMilnor.isDerivedLimit_map_derivedSectionsOverObject`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
