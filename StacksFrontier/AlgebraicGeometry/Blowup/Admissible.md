# Admissible blowups

Module `StacksFrontier.AlgebraicGeometry.Blowup.Admissible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A morphism `f : X' ⟶ X` is a `U`-admissible blowup for an open `U` of `X` (`IsAdmissibleBlowup U f`, Tag 080K) if there are an ideal sheaf `I` on `X` whose closed subscheme is of finite presentation over `X` and whose support is disjoint from `U`, and an isomorphism `e : X' ≅ Bl_I(X)` with `e.hom` followed by the blowup morphism equal to `f`. `isAdmissibleBlowup_blowUpToBase` shows that the blowup morphism itself is `U`-admissible under these two conditions on `I`.

`IsAdmissibleBlowup.isProper_of_fg` takes such an isomorphism and asks separately that `I` be finitely generated on every affine open; it transports properness of the blowup morphism across the isomorphism. The finite-generation hypothesis is not derived from finite presentation, and projectivity is not asserted. The module docstring also announces that an admissible blowup is separated, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080K](https://stacks.math.columbia.edu/tag/080K) | `IsAdmissibleBlowup` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Admissible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Blowup.IsAdmissibleBlowup.isSeparated`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
