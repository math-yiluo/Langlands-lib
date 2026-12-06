# An admissible blowup with open strict transform

Module `StacksFrontier.AlgebraicGeometry.Flatness.Compactification.StrictTransformOpenSubscheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S be separated and of finite type with S quasi-compact and quasi-separated, and assume f is an isomorphism over a quasi-compact open U of S. `AlgebraicGeometry.exists_isAdmissibleBlowup_isOpenImmersion_strictTransform` constructs a finitely presented closed centre disjoint from U and a U-admissible blowup on which the strict transform of f is an open immersion. First blow up a finite-type ideal supported on S ∖ U, then use a second admissible blowup to flatten the strict transform. The inverse image of U is the complement of an effective Cartier divisor, hence retrocompact and schematically dense; the flat separated strict transform that is an isomorphism there is an open immersion. The successive centres are combined into a single centre with compatible strict transform. `AlgebraicGeometry.strictTransformOpenImmersion_of_isIso_morphismRestrict` packages the same existence statement.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [081S](https://stacks.math.columbia.edu/tag/081S) | `exists_isAdmissibleBlowup_isOpenImmersion_strictTransform` |  |
| [081S](https://stacks.math.columbia.edu/tag/081S) | `strictTransformOpenImmersion_of_isIso_morphismRestrict` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Compactification/StrictTransformOpenSubscheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
