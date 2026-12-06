# Cohomology detects quasi-isomorphisms on the DG homotopy category

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryIsoDetection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring R, `DifferentialGradedModule.quasiIsomorphisms_iff_forall_isIso_degreeZeroCohomology` says that a morphism g of the homotopy category of right DG A-modules is a quasi-isomorphism exactly when H⁰(g[n]) is an isomorphism for every integer n.

Degree-zero cohomology is homological, and the acyclic modules form its kernel across shifts. The associated class of morphisms is the quasi-isomorphism class, so the homological-kernel criterion gives the equivalence. The statement uses the admissible-sequence pretriangulation and concerns a morphism of the homotopy category. The module docstring also describes the version for an arbitrary morphism of the derived category; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KW](https://stacks.math.columbia.edu/tag/09KW) | `quasiIsomorphisms_iff_forall_isIso_degreeZeroCohomology` | cohomology detects quasi-isomorphisms |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryIsoDetection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.isIso_degreeZeroCohomologyOnLocalization_map_shift_Q_map_iff`, `DifferentialGradedModule.isIso_iff_forall_isIso_degreeZeroCohomology`, `DifferentialGradedModule.isIso_iff_of_square`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
