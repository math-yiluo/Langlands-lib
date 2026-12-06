# Pushforward of the structure sheaf in Stein factorization

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.StructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a universally closed, quasi-separated map f : X → S with relative normalization factorization X → S′ → S, `isIso_app_toNormalization` proves that the first map induces an isomorphism on sections over the preimage in S′ of every affine open of S. Universal closedness makes all the sections integral over the base sections (`isIntegral_app_of_universallyClosed`), so the integral closure is the whole section ring.

The lemma `isIso_app_basicOpen` extends the comparison by localization when the inverse image of the affine open is quasi-compact and quasi-separated. Testing on the resulting basis of basic opens (`isIso_c_of_isIso_app_basicOpen`: a sheaf map that is an isomorphism on the basic opens of an affine cover is an isomorphism), `isIso_c_toNormalization` identifies 𝒪_S′ with the pushforward of 𝒪_X to S′. The theorem `isIso_c_toNormalization_of_isProper` specializes to proper f. The comparison is not generally with 𝒪_S.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03GY](https://stacks.math.columbia.edu/tag/03GY) | `isIso_c_toNormalization` | pushforward_structure_sheaf |
| [03H2](https://stacks.math.columbia.edu/tag/03H2) | `isIso_c_toNormalization_of_isProper` | structure_sheaf_pushforward |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/StructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
