# Derived-functor criteria for DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedFunctorCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let K(A) be the homotopy category of right DG modules over a DG algebra A over a commutative ring, with ring, algebra and modules in one universe. `DifferentialGradedModule.quasiIsomorphisms_isSaturatedMultiplicative'` shows that the quasi-isomorphisms of K(A) are multiplicative and satisfy MS4, and `acyclic_trW_isSaturatedMultiplicative` shows the same for the class `trW` of the acyclic objects, which equals it. A supplied quasi-isomorphism P → M with P left orthogonal to acyclics, or M → I with I right orthogonal to acyclics, gives the corresponding resolution in K(A) by applying the homotopy quotient (`exists_trW_leftOrthogonal_of_exists_quasiIso_leftOrthogonal`, `exists_trW_rightOrthogonal_of_exists_quasiIso_rightOrthogonal`). Here a quasi-isomorphism of DG modules is one whose underlying cochain map is a quasi-isomorphism.

If every M admits the indicated left or right resolution, `hasLeftDerivedFunctor_of_exists_quasiIso_leftOrthogonal` or `hasRightDerivedFunctor_of_exists_quasiIso_rightOrthogonal` gives a derived functor, in Mathlib's Kan extension sense, for any F : K(A) → ℋ. The right hypothesis also gives `isRightDerivable_of_exists_quasiIso_rightOrthogonal`: the right derived functor is everywhere defined in the sense of Tag 05SV (Tag 06XN(1)). The module docstring also lists the left counterpart of this statement; it is not in this file. These are applications of the orthogonal-resolution criteria in the homotopy category; the DG resolutions are hypotheses, not constructions.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedFunctorCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.isLeftDerivable_of_exists_quasiIso_leftOrthogonal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
