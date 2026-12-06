# Reindexing variables in the Proj of a polynomial ring

Module `StacksFrontier.AlgebraicGeometry.SegreEmbedding.ProjPoly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Renaming variables preserves total degree and gives a graded ring map `renameGradedHom`, functorial in the index map. When that map is a bijection, each positive-degree homogeneous element in the target comes from renaming back, so the morphism of projective spectra is defined everywhere (`irrelevant_le_map_renameGradedHom`). Renaming along the inverse gives the inverse morphism, and hence an isomorphism `projIsoOfEquiv`, for index types in one universe. The same construction gives `projIsoULiftIndex`, which strips a `ULift` from the index type `Fin (n+1)`.

The file names the Proj of a polynomial ring with its total-degree grading (`projPoly`); at `ULift ℤ` with variables indexed by `Fin (k + 1)` it is `projectiveSpaceAtUniverse k` by definition (`projPoly_fin`). `finProdEquiv n m : Fin (n + 1) × Fin (m + 1) ≃ Fin (n * m + n + m + 1)` gives the reindexing `projPolyProdIso`, and over `ULift ℤ` this identifies the Proj of the polynomial ring on the pairs with `projectiveSpaceAtUniverse (n * m + n + m)`, the target of the Segre embedding (`segreTargetIso`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreEmbedding/ProjPoly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
