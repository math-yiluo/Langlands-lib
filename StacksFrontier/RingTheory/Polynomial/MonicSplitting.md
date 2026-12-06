# A finite free extension splitting the relations of a finite algebra

Module `StacksFrontier.RingTheory.Polynomial.MonicSplitting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Any finite `R`-algebra `S` admits a base change along an injective map to a finite free `R`-algebra `R'` such that the base-changed algebra is a quotient of a polynomial algebra with one split monic relation in each variable. The proof takes monic equations for a finite generating family and adjoins roots in finite free extensions until those equations split. Their evaluation at the generators gives the surjection.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0531](https://stacks.math.columbia.edu/tag/0531) | `exists_finite_free_extension_quotient_split_polynomials` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Polynomial/MonicSplitting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `exists_finite_free_algebra_factor`, `exists_monic_eq_X_sub_C_mul_of_isRoot`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
