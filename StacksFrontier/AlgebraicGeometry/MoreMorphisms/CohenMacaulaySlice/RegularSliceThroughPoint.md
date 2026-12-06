# Flat regular slices through Cohen–Macaulay points

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.RegularSliceThroughPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism locally of finite presentation and flat at x, germs forming a regular sequence in the fibre local ring are represented by sections on an affine neighborhood whose zero scheme contains x. The resulting immersion is regular, remains regular on arbitrary base change, and its zero scheme is flat and locally of finite presentation over the base. This is `Stacks.AlgebraicGeometry.exists_affineOpen_regularImmersion_flat_of_isRegular_fiber` (Tag 06LI), the conditional version with its hypotheses discharged by `statement063I` and `statement063W`; `relativeRegularSliceStatement` restates it as `RelativeRegularSliceStatement`.

If the morphism is Cohen–Macaulay at x with the indicated locally Noetherian fibres, and x is closed in its fibre, take a sequence of maximal length in the fibre and apply this slice. A further restriction gives a regular immersion flat, locally finitely presented and locally quasi-finite over the base, with set-theoretically one point in the fibre through x. This is `exists_regularImmersion_flat_locallyQuasiFinite_singleton_fiber_of_isCohenMacaulayAt` (Tag 0570), the conditional version with its slice hypothesis discharged by `relativeRegularSliceStatement`; `statement0570` restates it as `Statement0570`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06LI](https://stacks.math.columbia.edu/tag/06LI) | `exists_affineOpen_regularImmersion_flat_of_isRegular_fiber` |  |
| [0570](https://stacks.math.columbia.edu/tag/0570) | `exists_regularImmersion_flat_locallyQuasiFinite_singleton_fiber_of_isCohenMacaulayAt` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.3.8 | `exists_affineOpen_regularImmersion_flat_of_isRegular_fiber` | c) ⇒ b') for F = O_X |
| EGA | IV 19.2.9 | `exists_regularImmersion_flat_locallyQuasiFinite_singleton_fiber_of_isCohenMacaulayAt` | x closed in fibre |
| EGA | IV 17.16.1 | `exists_regularImmersion_flat_locallyQuasiFinite_singleton_fiber_of_isCohenMacaulayAt` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/RegularSliceThroughPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
