# Regular schemes and the singular locus

Module `StacksFrontier.AlgebraicGeometry.Properties.Regular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`StacksIsRegular` asks that each point admit an affine neighbourhood with regular ring of sections. Here a regular ring is Noetherian and regular local at every prime. The theorem `isNormal_of_isRegular` identifies each stalk with a prime localization of a regular ring. Such a localization is an integrally closed domain, giving normality.

`regularLocus` is the set of points with regular local ring and `singularLocus` is its complement. No openness of the regular locus is asserted.

The module docstring and the tag notes call the definition `IsRegular`, its name in the source; the docstring also names `isLocallyNoetherian_of_isRegular` and `isRegular_tfae`, which are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02IS](https://stacks.math.columbia.edu/tag/02IS) | `StacksIsRegular` | the source's requirement on `𝒪_X(U)`, Noetherian *and* regular, is Mathlib's class `IsRegularRing`: it extends `IsNoetherianRing`, and its further field is that the localization at every prime is a regular local ring. Both halves of the requirement are therefore written into this definition, the Noetherian one recoverable as `IsRegularRing.toIsNoetherian`; see the module docstring |
| [0569](https://stacks.math.columbia.edu/tag/0569) | `isNormal_of_isRegular` | a regular scheme is normal; the sole hypothesis is `IsRegular` of Tag 02IS, whose `IsRegularRing` already carries Noetherianness, so nothing beyond the source is assumed |
| [07R1](https://stacks.math.columbia.edu/tag/07R1) | `regularLocus` | regular locus |
| [07R1](https://stacks.math.columbia.edu/tag/07R1) | `singularLocus` | singular locus |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.12.1 | `regularLocus` | Reg(X) |
| EGA | IV 7.3.12 | `regularLocus` | special case |
| EGA | IV 6.12.1 | `singularLocus` | Sing(X) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/Regular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsRegular` is `AlgebraicGeometry.StacksIsRegular` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
