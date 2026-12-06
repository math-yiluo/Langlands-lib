# Coordinate evaluation in the jet quotient

Module `StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.KernelDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `X → Spec k`, a module L and `x ∈ X`, `Stacks.ImmersionEvaluationSurjective.evalQuotient` is `L_x/𝔪_x²L_x`, with its k-vector space structure from the base map to `𝒪_(X, x)`. `evalCoord` sends `c ∈ k^(n + 1)` to the class of `∑ⱼ cⱼ (s_j)_x` for the given sections `s_j`.

If this linear map is surjective, rank–nullity gives `dimₖ ker(evₓ) = (n + 1) − dim_k(L_x/𝔪_x²L_x)` (`finrank_ker_evalCoord`), and the target dimension is at most `n + 1` (`finrank_evalQuotient_le`). Surjectivity is an explicit hypothesis. Neither invertibility of L nor generation by the sections is needed for these statements. The surjectivity of the evaluation at a closed point over an algebraically closed field, and the dimension statements in that situation, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ImmersionEvaluationSurjective/KernelDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 9 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.ImmersionEvaluationSurjective.evalQuotient_smul_def`, `Stacks.ImmersionEvaluationSurjective.finrank_evalQuotient_le_of_isClosed`, `Stacks.ImmersionEvaluationSurjective.finrank_ker_evalCoord_of_isClosed`, `Stacks.ImmersionEvaluationSurjective.surjective_evalCoord`, `Stacks.ImmersionEvaluationSurjective.surjective_evalCoord_of_isClosed`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
