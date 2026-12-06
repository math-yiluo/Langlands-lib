# Normality, Nagata property, and properness of a normalized blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.NormalizedBlowUpNagata`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume every quasi-compact open of `X` has finitely many irreducible components and `x ∈ X` has closed singleton. The instance `isNormal_normalizedBlowUpScheme` gives normality of the normalized blowup at `x`, as the normalization of a scheme is normal; it does not assume `X` Nagata.

The other two results take `IsNagataScheme X` as an explicit hypothesis. A Nagata scheme is locally Noetherian, so the blowup at `x` is proper over `X`, hence locally of finite type, hence Nagata, and its normalization is finite. Finiteness of the normalization makes the normalized blowup Nagata (`isNagataScheme_normalizedBlowUpScheme`), and composing the finite normalization morphism with the proper blowup morphism gives `isProper_normalizedBlowUp`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BFT](https://stacks.math.columbia.edu/tag/0BFT) | `isNormal_normalizedBlowUpScheme` | normal |
| [0BFT](https://stacks.math.columbia.edu/tag/0BFT) | `isNagataScheme_normalizedBlowUpScheme` | Nagata |
| [0BFT](https://stacks.math.columbia.edu/tag/0BFT) | `isProper_normalizedBlowUp` | proper over the base |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/NormalizedBlowUpNagata.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
