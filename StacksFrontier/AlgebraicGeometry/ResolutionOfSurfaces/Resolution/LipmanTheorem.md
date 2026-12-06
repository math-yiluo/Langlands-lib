# Lipman's four equivalent conditions for resolving a surface

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.LipmanTheorem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a two-dimensional integral Noetherian scheme, `tfae_exists_isAlteration_isRegular` (Tag 0BGP) states that the following conditions are equivalent: existence of a regular alteration, existence of an ordinary resolution, existence of a resolution by normalized blowups, and finite normalization whose singular locus is finite and whose completed local rings at singular points are normal.

This is the form of the equivalence that does not carry an additional Gorenstein-chain premise. It applies the conditional equivalence `tfae_exists_isAlteration_isRegular_of_gorensteinChain` of another file using the theorem `exists_singularPointBlowupChain_isGorenstein`, proved elsewhere, producing a normal chain with Gorenstein endpoint from a rational surface singularity admitting a dualizing complex.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BGP](https://stacks.math.columbia.edu/tag/0BGP) | `tfae_exists_isAlteration_isRegular` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/LipmanTheorem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
