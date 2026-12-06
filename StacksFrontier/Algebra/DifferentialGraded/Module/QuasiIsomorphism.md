# Acyclic DG modules and localization at quasi-isomorphisms

Module `StacksFrontier.Algebra.DifferentialGraded.Module.QuasiIsomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring R, with A, its DG modules and the homotopy category K(A) all in one universe, `DifferentialGradedModule.acyclic'` and `DifferentialGradedModule.quasiIsomorphisms'` are the acyclic objects and quasi-isomorphisms in K(A), defined through the underlying cochain complexes. A morphism of K(A) is in `quasiIsomorphisms'` when every DG map representing it is a quasi-isomorphism; for a DG map g, `quasiIsomorphisms_map_iff'` shows that its class is one exactly when g is. One representative suffices because homotopic maps induce the same maps on cohomology (`quasiIso_of_homotopic'`).

Degree-zero cohomology `degreeZeroHomologyOnHomotopy` is homological on K(A) (`degreeZeroHomologyOnHomotopy_isHomological`): admissible short exact sequences give short exact sequences of underlying complexes and hence cohomology exactness on their triangles. Cohomology in every degree is degree-zero cohomology after a corresponding shift, so its homological kernel is precisely `acyclic'` (`homologicalKernel_degreeZeroHomology_eq_acyclic`). This proves the triangulated closure of acyclics (`acyclic_isTriangulated'`), and identifying the maps that induce isomorphisms on all shifted degree-zero cohomology proves `acyclic_trW_eq_quasiIsomorphisms'`: the quasi-isomorphisms are exactly the morphisms with acyclic cone. They admit a right calculus of fractions (`quasiIsomorphisms_hasRightCalculusOfFractions'`) and form a saturated system (`quasiIsomorphisms_isSaturated'`). `degreeZeroCohomologyDescent'`, of type `DegreeZeroCohomologyDescent'`, gives degree-zero cohomology on K(A) and on the localization at `quasiIsomorphisms'`, with the isomorphisms expressing both factorizations; `degreeZeroCohomologyOnHomotopy'`, `degreeZeroCohomologyOnLocalization'` and `degreeZeroCohomologyOnHomotopyIso'` are its components.

The triangulated structure on K(A) is `DifferentialGradedModule.instPretriangulatedHomotopyCategory'`, whose distinguished triangles are those of admissible short exact sequences, made a local instance here; the triangulated statements refer to it. The module docstring also says that the acyclic modules form a strictly full, saturated subcategory and that the localization kills exactly them; these statements are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KW](https://stacks.math.columbia.edu/tag/09KW) | `acyclic'` | acyclic subcategory |
| [09KW](https://stacks.math.columbia.edu/tag/09KW) | `quasiIsomorphisms'` | quasi-isomorphisms |
| [09KW](https://stacks.math.columbia.edu/tag/09KW) | `degreeZeroCohomologyDescent'` | factorization of degree-zero cohomology |
| [09KW](https://stacks.math.columbia.edu/tag/09KW) | `quasiIsomorphisms_map_iff'` | quasi-isomorphisms represented by DG-module maps |
| [09KW](https://stacks.math.columbia.edu/tag/09KW) | `acyclic_isTriangulated'` | triangulated subcategory |
| [09KW](https://stacks.math.columbia.edu/tag/09KW) | `acyclic_trW_eq_quasiIsomorphisms'` | associated multiplicative system |
| [09KW](https://stacks.math.columbia.edu/tag/09KW) | `quasiIsomorphisms_isSaturated'` | saturated multiplicative system |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/QuasiIsomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 40 are kept. The 5 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.acyclic_isClosedUnderIsomorphisms'`, `DifferentialGradedModule.acyclic_isSaturated'`, `DifferentialGradedModule.degreeZeroCohomologyOnLocalizationIso'`, `DifferentialGradedModule.localization_kernel_eq_acyclic'`, `DifferentialGradedModule.toCochainComplex_d_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
