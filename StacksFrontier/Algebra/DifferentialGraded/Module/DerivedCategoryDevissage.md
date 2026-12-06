# Dévissage from shifts of the regular differential graded module

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryDevissage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a differential graded algebra over a commutative ring, with one universe for the ring, algebra, modules and coproduct indices. The theorem `DifferentialGradedModule.property_of_coproducts_of_two_out_of_three_of_shifts` states that a property of derived objects holds everywhere if it holds on every shift of the regular module, is closed under coproducts and has each of the three two-out-of-three implications for distinguished triangles. The derived category is `derivedCategory' A`, which has all coproducts indexed in that universe (the instance `hasCoproducts_derivedCategory`). Isomorphism invariance is not assumed; it is derived from the triangle hypothesis and the property at the unshifted regular module.

The lemma `exists_propertyP_telescope` supplies, for every module, a quasi-isomorphism from a module P with a property-(P) filtration and an admissible short exact sequence S → S → P whose outer term S is isomorphic to the direct sum of the filtration stages. The bottom stage and successive quotients are sums of shifts of the regular module. Their admissible short exact sequences give the property at every stage, and the telescope gives it for the resolution. Localization transfers it to the original derived object.

The comparisons used are `directSumObjIsoSigma` (the explicit direct sum is the chosen coproduct), `uliftDirectSumIso` (a direct sum over ℕ is the direct sum of the family reindexed over `ULift ℕ`) and `directSumObjIsoDirectSumShifts` (the explicit direct sum of shifts A[kᵢ] is `directSumShifts`). The module docstring also describes a version with the carrier of the algebra in a universe of its own; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FQE](https://stacks.math.columbia.edu/tag/0FQE) | `property_of_coproducts_of_two_out_of_three_of_shifts` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryDevissage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 77 declarations of the source file 13 are kept. The 64 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
