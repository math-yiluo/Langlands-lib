# Dualizing complexes on a locally Noetherian scheme

Module `StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexScheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For K ∈ D(𝒪_X) on a locally Noetherian scheme and an affine open U, `Stacks.Duality.HasDualizingModelOn` requires K|_U to be isomorphic to the associated complex of a ring-theoretic dualizing complex over Γ(U,𝒪_X), transported along U ≅ Spec Γ(U,𝒪_X). Restriction and the associated-sheaf functor are exact, so the comparison takes place in D(𝒪_U). `Stacks.Duality.IsDualizingComplex` requires this on every affine open. `Stacks.Duality.hasDualizingModelOn_of_iso` and `Stacks.Duality.isDualizingComplex_of_iso` give invariance under isomorphism by restricting the isomorphism to the affine opens.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A87](https://stacks.math.columbia.edu/tag/0A87) | `IsDualizingComplex` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingComplexScheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
