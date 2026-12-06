# The reduced closure of a point

Module `StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosureSubscheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme X and point `x ∈ X`, let Z be the reduced closed subscheme supported on `closure({x})`. `AlgebraicGeometry.Scheme.IdealSheafData.stacks_isIntegral_subscheme_vanishingIdeal_closure` proves that Z is integral: it is reduced by construction and irreducible because its support is the closure of a singleton. `subschemeι_genericPoint_vanishingIdeal_closure` proves that its generic point maps to x; a closed embedding identifies the closure of the image of that generic point with the support, so uniqueness of the generic point in X applies. Neither statement requires X to be locally Noetherian.

The module docstring also announces that a closed subscheme of a locally Noetherian scheme is locally Noetherian; that result is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 1.1.2 | `Scheme.IdealSheafData.stacks_isIntegral_subscheme_vanishingIdeal_closure` | integrality of Z(x) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentPushforwardCriteria/ClosureSubscheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.IdealSheafData.isLocallyNoetherian_subscheme`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure` is `AlgebraicGeometry.Scheme.IdealSheafData.stacks_isIntegral_subscheme_vanishingIdeal_closure` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
