# Classical right derived functors as cohomology of total derivation

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.SingleObject`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor F of abelian categories, with enough injectives and the stated existence of K-injective resolutions, `homologyTotalRightDerivedSingleIso` identifies degree-n cohomology of a supplied unbounded right derived functor on M[0] with the classical RⁿF(M). The comparison uses an injective resolution of M extended by zero to integer degrees; applying F degreewise commutes with that extension (`mapHomologicalComplexExtendNatIso`).

The shifted comparison `homologyTotalRightDerivedSingleShiftIso` computes Hᵐ of the derived image of M placed in degree a as RⁿF(M) for n natural and m−a=n, using the shift-commutation of the derived functor.

The module docstring also announces a vanishing statement and, for left exact F, an identification of Hᵃ with F(M); they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/UnboundedDerivedFunctor/SingleObject.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.DerivedFunctor.homologyTotalRightDerivedSingleSelfIso`, `Stacks.DerivedFunctor.isZero_homologyTotalRightDerived_single_of_rightDerived_isZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
