# The underlying-complex functor on the DG derived category

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedForgetful`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring R, with the modules in the universe of R, and assume a derived category of R-modules (`HasDerivedCategory`). `DifferentialGradedModule.derivedForget` sends the derived category `derivedCategory' A` of right DG A-modules to the derived category of R-modules by taking the underlying cochain complex.

`Q_map_toCochainMap_eq_of_homotopy` shows that forgetting the action sends a DG homotopy to an ordinary homotopy, which gives equality after passage to the derived category. This produces `forgetHomotopyToDerivedCategory` and its quotient comparison `forgetHomotopyToDerivedCategoryIso`. On a representative DG map, a quasi-isomorphism becomes an isomorphism after forgetting (`quasiIsomorphisms_isInvertedBy_forgetHomotopyToDerivedCategory`), so localization yields `derivedForget` with its natural comparison `derivedForgetFactorization`. The functor is not shown to be triangulated. The module docstring also describes the compatibility with cohomology and the reflection of isomorphisms; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedForgetful.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.derivedForgetHomologyIso`, `DifferentialGradedModule.derivedForget_reflectsIsomorphisms`, `DifferentialGradedModule.isIso_iff_isIso_derivedForget_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
