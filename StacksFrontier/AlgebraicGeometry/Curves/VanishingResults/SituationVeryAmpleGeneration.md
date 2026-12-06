# Very ample sections and dualizing vanishing over an algebraically closed field

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SituationVeryAmpleGeneration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the standing proper dimension-one situation the scheme is not a subsingleton (`not_subsingleton`), and the Jacobson property gives a second closed point distinct from any given closed point (`exists_isClosed_singleton_ne`). Over an algebraically closed field, for a relatively very ample invertible L, `exists_mem_nonvanishingLocus` supplies a global section nonvanishing at any chosen point: choose a closed specialization, separate it from another closed point with a section, and pass to the given point by openness. These nonvanishing sections generate L on stalks, giving `nonempty_generatingSections_of_isRelativelyVeryAmple`.

An invertible L of degree at least two is not trivial, since a module isomorphic to 𝒪_X has degree zero (`not_isTrivial_of_two_le_invertibleCurveDegree`). For a very ample invertible L of degree at least two over an algebraically closed field, `subsingleton_globalSections_tensorPowerModule_neg_one` gives H⁰(X, L^{⊗ -1}) = 0 and `isZero_cohomologyOverField_one_dualizing_tensorSheaf` gives H¹(X, ω_X ⊗ L) = 0, where ω_X is the dualizing sheaf `Stacks.Duality.dualizingSheafOverField f`. Both apply imported results for a nontrivial invertible module with generating sections to the two facts above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/SituationVeryAmpleGeneration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
