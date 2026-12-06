# Evaluating derived Hom at a right-orthogonal module

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomOrthogonal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Q : K(A) → D(A) localize at quasi-isomorphisms. For I right orthogonal to acyclics, `quasiIsomorphismsQ_map_bijective_of_rightOrthogonal` identifies maps X → I before and after localization. If every DG module admits a quasi-isomorphism into such a module, `hasPointwiseRightDerivedFunctor_of_exists_quasiIso_rightOrthogonal` gives pointwise right derivation for any functor on K(A). In general, `CategoryTheory.Functor.isIso_app_of_bijective_of_isRightDerivedFunctor` shows that for a functor F with a pointwise right derived functor along a localization L, the unit of any right derived functor is invertible at an object I such that L is bijective on all maps into I: the identity of L(I) is then terminal in the comma category computing the pointwise Kan extension. Together these give `isIso_app_of_rightOrthogonal`, invertibility of the unit at a right-orthogonal I.

For a DG (A,B)-bimodule, `DerivedHomData.isIso_comparison_app_of_rightOrthogonal` applies this to internal Hom on K(B) followed by localization in D(A): at a right-orthogonal I the ordinary and derived values agree. The resolution hypothesis applies to all DG B-modules, while the conclusion is pointwise at I. The module docstring also lists the resulting isomorphism of derived Hom with ordinary Hom at I as a declaration; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedHomOrthogonal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.DerivedHomData.comparisonIso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
