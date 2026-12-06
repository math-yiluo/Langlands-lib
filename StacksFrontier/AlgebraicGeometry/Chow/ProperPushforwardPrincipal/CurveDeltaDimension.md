# Dimension of an integral scheme in the field Chow situation

Module `StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.CurveDeltaDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field `k`, `fieldChowSituation_jacobsonSpace` gives the Jacobson space instance on the base of `fieldChowSituation k`, the spectrum of `k`.

Let `X` be integral with a locally finite type morphism `p` to this base. If the topological Krull dimension of `X` equals a natural number `n`, then `relativeDimension_fieldChowSituation_genericPoint` computes the integer relative dimension of `p` at the generic point as `n`. The comparison theorem of Stacks 02QO, applied to the identity of `X`, gives the natural-number truncation of relative dimension, and nonnegativity gives the integer equality.

Under the same assumptions, `schemeDeltaDimension_fieldChowSituation_eq_of_topologicalKrullDim_eq` computes the scheme delta-dimension as `n` in the extended integers, by expressing it as the relative dimension at the generic point. The module docstring also announces the projective line over `k` with its structure morphism and the result that it has delta-dimension one; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/CurveDeltaDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Chow.projectiveLineOverField`, `Stacks.Chow.projectiveLineOverField_isProper`, `Stacks.Chow.projectiveLineOverField_locallyOfFiniteType`, `Stacks.Chow.projectiveLineOverField_residueDegree`, `Stacks.Chow.schemeDeltaDimension_projectiveLine`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
