# Dimension of the first infinitesimal neighbourhood at a smooth closed point

Module `StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.JetFinrank`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X smooth over an algebraically closed field k and x closed of local dimension n, `finrank_jetQuotient_of_isClosed` gives `dim_k(𝒪_(X, x)/𝔪_x²) = n + 1`. The regular local ring has cotangent dimension n, using equality of stalk dimension and local scheme dimension at a closed point. Its residue field is k, and the quotient by `𝔪_x²` has dimension the sum of the cotangent and residue-field dimensions, using the exact sequence with kernel `𝔪ₓ/𝔪ₓ²`.

`exists_natCast_eq_topologicalKrullDimAt_of_isClosed` shows that the local dimension is a natural number at every closed point of a scheme smooth over a field, without assuming algebraic closedness. For invertible L, `finrank_evalQuotient_of_isClosed` transfers the calculation over algebraically closed k to `L_x/𝔪_x²L_x` using its comparison with the quotient of the stalk ring.

The k-vector space structures on these quotients are restriction of scalars along `baseGerm f x`, the structure map read in the stalk, and the local dimension n is the hypothesis `stacksTopologicalKrullDimAt X x = n`. The kernel dimension of the evaluation and the inequality n + 1 ≤ r that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ImmersionEvaluationSurjective/JetFinrank.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.JetFinrank.finrank_ker_evalCoord_of_smooth`, `Stacks.JetFinrank.succ_le_of_smooth`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
