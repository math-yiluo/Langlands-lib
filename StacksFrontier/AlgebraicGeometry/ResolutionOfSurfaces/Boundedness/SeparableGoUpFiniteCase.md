# The cohomology bound on finite birational models

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.SeparableGoUpFiniteCase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integral scheme birational over the spectrum of a domain, its function field is a fraction field of that domain with the algebra structure `baseFunctionFieldAlgebra` induced by global sections and the generic germ (`isFractionRing_of_isBirational`). For X → Spec A, Y → Spec B and π : Y → X forming a commuting square over A → B, `firstCohomologyRestrictEquiv` identifies the A-module structure on H¹(Y, 𝒪_Y) through X with restriction of scalars from B.

In `length_firstCohomology_le_of_isFinite`, for domains A, B, integral X and Y birational over Spec A and Spec B, and Y → X finite surjective with X normal, a trace identity for bⱼ, eⱼ ∈ B and d ∈ A assumed in every compatible fraction-field model yields the A-length bound n · length_A H¹(X, 𝒪_X) plus the A-length of the d-torsion of H¹(Y, 𝒪_Y). The proof applies the geometric trace bound `length_firstCohomology_le` to the images of `bⱼ`, `eⱼ` among the global functions of `Y`, with the trace identity read in the function fields of `X` and `Y`. Neither normality of `A` nor finiteness of `A → B`, which the docstrings mention, is a hypothesis of the theorem.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpFiniteCase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SeparableGoUp.baseFunctionFieldAlgebra_algebraMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
