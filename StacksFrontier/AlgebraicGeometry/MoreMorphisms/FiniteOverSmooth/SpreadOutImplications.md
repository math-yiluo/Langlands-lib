# Conditional étale-local finite-over-smooth factorization

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.SpreadOutImplications`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.statement057J_of_statement055W` derives the elementary étale spreading result `Statement057J` from `Statement055W`. With that same hypothesis, `exists_finite_over_smooth_geometricallyIntegral_of_statement055W` factors a locally finite-type morphism f near x, after elementary étale neighborhoods of x and f(x), as a finite map π followed by a smooth map h with geometrically integral fibres. The relative dimension of h equals the local dimension of the original fibre. The fibre of π through the distinguished source point contains only that point, and the indicated residue-field extension for h is purely transcendental. If f is locally finitely presented, π is finitely presented. The proof supplies the derived `Statement057J` to the finite-over-smooth factorization theorem.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/SpreadOutImplications.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
