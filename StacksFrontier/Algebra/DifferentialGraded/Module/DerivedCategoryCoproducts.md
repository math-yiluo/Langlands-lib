# Direct sums in the derived category of a differential graded algebra

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryCoproducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a differential graded algebra `A` over a commutative ring, `DifferentialGradedModule.derivedCategoryQ_preservesCoproducts` states that the functor from right differential graded modules to their derived category preserves coproducts. The modules, base ring, algebra and index types use one universe.

The construction `directSumObj` forms the sum of the underlying modules, with pointwise grading and differential. The maps `directSumInj` and `directSumDesc` give its coproduct property (`isColimit_directSumObj`). The construction `directSumHomotopy` assembles component homotopies; consequently maps out of the image of the direct sum in the homotopy category are determined by the coprojections. The direct sum `directSumMap` of a family of quasi-isomorphisms is a quasi-isomorphism (`isQuasiIsomorphism_directSumMap`), using the cycle-and-boundary criterion and finite support.

For families left orthogonal to the acyclic objects, their direct sum remains left orthogonal (`leftOrthogonal_acyclic_directSumObj`), and maps out of such a module are computed in the homotopy category without change after localization (`map_q_bijective_of_leftOrthogonal`). This gives `isColimit_q_mapCocone_directSumObj` for that family. Every family can be replaced by a family of modules left orthogonal to acyclics via quasi-isomorphisms, using property-(P) resolutions (`exists_isQuasiIsomorphism_leftOrthogonal`). The induced map of direct sums is inverted by localization, transferring the coproduct property to the original family.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09QI](https://stacks.math.columbia.edu/tag/09QI) | `derivedCategoryQ_preservesCoproducts` | direct_sums |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryCoproducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 50 declarations of the source file 47 are kept. The 3 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.directSumMap_toFun_apply`, `DifferentialGradedModule.mem_directSumGrading`, `DifferentialGradedModule.mem_directSumObj_grading`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
