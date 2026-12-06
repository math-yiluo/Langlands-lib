# Reduced structures on closed subschemes

Module `StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf `I` on a scheme `X`, `Scheme.IdealSheafData.isReduced_subscheme` proves that the cut-out closed subscheme is reduced if the component ideal on every affine open is radical. The affine cover by spectra of quotient rings reduces the assertion to reducedness of quotients by radical ideals. The instances `isReduced_subscheme_radical` and `stacks_isReduced_subscheme_vanishingIdeal` apply to the radical of an ideal sheaf and the vanishing ideal sheaf of a closed subset, respectively.

For a closed subset `Z`, `range_subschemeι_vanishingIdeal` identifies the range of the corresponding closed immersion with `Z` using the support of its vanishing ideal sheaf. For any `I`, `irreducibleSpace_subscheme` shows that an irreducible range makes the subscheme irreducible, since its closed immersion is a homeomorphism onto that range. The general reducedness criterion takes radicality as an explicit hypothesis; it is not an instance.

Stacks Project, Tag 01J3, reduced closed structure.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 5.1.2 | `isReduced_subscheme_radical` | more general |
| EGA | I 5.1.2 | `stacks_isReduced_subscheme_vanishingIdeal` | reducedness |
| EGA | I 5.2.1 | `stacks_isReduced_subscheme_vanishingIdeal` | (b) reduced, closed case |
| EGA | I 5.1.3 | `stacks_isReduced_subscheme_vanishingIdeal` | more general |
| EGA | I 5.5.4 | `stacks_isReduced_subscheme_vanishingIdeal` | partial |
| EGA | II 6.5.1 | `stacks_isReduced_subscheme_vanishingIdeal` | partial |
| EGA | IV 3.4.1 | `stacks_isReduced_subscheme_vanishingIdeal` | partial |
| EGA | IV 4.9.4 | `stacks_isReduced_subscheme_vanishingIdeal` | partial |
| SGA | 3 XV 3.2 | `stacks_isReduced_subscheme_vanishingIdeal` | partial |
| SGA | 6 X 1.1.2 | `stacks_isReduced_subscheme_vanishingIdeal` | reducedness of Z(x) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ReducedInducedSubscheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal` is `AlgebraicGeometry.Scheme.IdealSheafData.stacks_isReduced_subscheme_vanishingIdeal` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 10 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
