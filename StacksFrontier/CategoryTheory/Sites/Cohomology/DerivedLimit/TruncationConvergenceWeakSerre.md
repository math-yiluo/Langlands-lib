# Truncation convergence in the Olsson–Laszlo situation

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.TruncationConvergenceWeakSerre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a derived object whose cohomology sheaves all lie in the weak Serre class of an Olsson–Laszlo situation, the comparison to a derived inverse limit of its lower truncation tower is invertible (Tag 0D6S): this is `isIso_to_isDerivedLimit_truncGETower_of_derivedCategoryB`, where the derived limit is given by its distinguished triangle and the map `c` is pinned down by requiring its composites with the projections to be the truncation maps. The proof applies the general convergence criterion `isIso_to_isDerivedLimit_truncationGETower` with the situation's cofinal coverings and the bound `d_V`, constant in the degree; since every cohomology sheaf of the object lies in the class, the criterion's vanishing hypothesis is the situation's own. The file also supplies products for the tower using enough injectives: `hasProduct_truncGETower_of_enoughInjectives` for an abelian category with countable products and enough injectives, and the instance `hasProduct_truncGETower_olssonLaszlo` in the situation.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0D6S](https://stacks.math.columbia.edu/tag/0D6S) | `isIso_to_isDerivedLimit_truncGETower_of_derivedCategoryB` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/TruncationConvergenceWeakSerre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
