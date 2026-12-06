# Properties of normalized blowups at closed points

Module `StacksFrontier.AlgebraicGeometry.Normalization.NormalizedBlowUpSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Nagata scheme `X` whose quasi-compact opens have finitely many irreducible components, and a closed point `x`, `isNormal_isNagataScheme_and_isProper_normalizedBlowUp` proves that the normalized blowup at the reduced point `x` is normal and Nagata and its map to `X` proper. The blowup in the vanishing ideal of `x` is locally of finite type over `X`, hence Nagata, so its normalization is finite, normal and Nagata; the composite of the proper blowup and the finite normalization is proper.

`NormalizedBlowUpSeq` records a finite sequence of these blowups at closed points, indexed by its top scheme and composite to the base. `NormalizedBlowUpSeq.properties` proves the top scheme is Nagata, locally Noetherian and normal, and the composite proper, when the base is Nagata, locally Noetherian and normal. Induct on the sequence and apply the one-step theorem at each centre.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BFT](https://stacks.math.columbia.edu/tag/0BFT) | `isNormal_isNagataScheme_and_isProper_normalizedBlowUp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Normalization/NormalizedBlowUpSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
