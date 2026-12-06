# Localizing a geometrically normal algebra

Module `StacksFrontier.RingTheory.GeometricallyNormal.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.IsGeometricallyNormal.of_isLocalization`: if `A` is geometrically normal over a field `k` and `A'` is a localization of `A` at a submonoid `S` (an `A`-algebra with `IsLocalization S A'` and `IsScalarTower k A A'`), then `A'` is geometrically normal over `k`. For each field `k'/k`, `k' ⊗[k] A'` is the localization of `k' ⊗[k] A` at the image of `S`, and a localization of a normal ring is normal.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06DE](https://stacks.math.columbia.edu/tag/06DE) | `IsGeometricallyNormal.of_isLocalization` | The source's `S⁻¹A` is spelled abstractly as an `A`-algebra `A'` with `IsLocalization S A'` and `IsScalarTower k A A'`, so that the fraction field of a domain and the localizations at primes are instances of the statement rather than transports of it. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyNormal/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
