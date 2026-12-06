# Local characterizations of J-2 schemes

Module `StacksFrontier.AlgebraicGeometry.SchemeJTwoLocal.JTwoTFAE`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally Noetherian scheme, `isJ2_tfae` proves four equivalent conditions in Tag 07R4: the scheme is J-2; some open cover consists of J-2 schemes; every affine open has J-2 section ring (the ring condition `StacksIsJ2`); and some affine open cover has J-2 section rings. Here J-2 requires openness of the regular locus for every scheme locally of finite type over the given scheme.

`isOpen_regularLocus_spec_iff` says that the regular locus of Spec R is open exactly when R is J-1 (`StacksIsJ1`). To test the scheme condition from an affine cover, a locally finite type morphism admits affine charts above the cover where the induced rings are finite type over the chart rings. The ring J-2 condition gives openness there, and these charts detect global openness (`isOpen_regularLocus_of_affineJ2_cover`). The file also proves, by composition, that a locally Noetherian scheme locally of finite type over a locally Noetherian J-2 scheme is J-2 (`isJ2_of_locallyOfFiniteType_of_isLocallyNoetherian`). The module docstring also announces this inheritance without the hypothesis on the source; that form is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07R4](https://stacks.math.columbia.edu/tag/07R4) | `isJ2_tfae` | equivalent conditions |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.8.6 | `isOpen_regularLocus_of_affineJ2_cover` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SchemeJTwoLocal/JTwoTFAE.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.isJ2_of_locallyOfFiniteType'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
