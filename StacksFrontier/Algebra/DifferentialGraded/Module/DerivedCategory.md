# Localization at quasi-isomorphisms of right DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring R, `DifferentialGradedModule.derivedCategory'` is the localization of the homotopy category of right DG A-modules at `quasiIsomorphisms' A`. The instances `quasiIsomorphisms_hasLeftCalculusOfFractions'` and `quasiIsomorphisms_isCompatibleWithTriangulation'` state that this class of morphisms has a left calculus of fractions and is compatible with the triangulation, so the localization is triangulated and the quotient functor is exact. Both are proved by rewriting along `acyclic_trW_eq_quasiIsomorphisms'`, which identifies the quasi-isomorphisms with the morphisms whose cone is acyclic, and using the instances for that class.

The triangulation is the admissible-sequence pretriangulated structure `DifferentialGradedModule.instPretriangulatedHomotopyCategory'`, which is not a global instance; this file makes it a local instance. R, the algebra and the modules lie in a single universe. The module docstring also states the identification with the Verdier quotient and the uniqueness of the descent of degree-zero cohomology; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KX](https://stacks.math.columbia.edu/tag/09KX) | `derivedCategory'` | derived category |
| [09KX](https://stacks.math.columbia.edu/tag/09KX) | `DifferentialGradedModule.degreeZeroCohomologyOnLocalization'` | degree-zero cohomology on the derived category |
| [09KX](https://stacks.math.columbia.edu/tag/09KX) | `DifferentialGradedModule.degreeZeroCohomologyOnLocalizationIso'` | factorization of degree-zero cohomology through the derived category |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.degreeZeroCohomology_unique'`, `DifferentialGradedModule.derivedCategory_eq_verdierQuotient'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
