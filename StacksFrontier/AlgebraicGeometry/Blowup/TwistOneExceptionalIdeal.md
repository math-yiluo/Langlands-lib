# The first twisting sheaf is the exceptional ideal

Module `StacksFrontier.AlgebraicGeometry.Blowup.TwistOneExceptionalIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme and quasi-coherent ideal sheaf `I`, `twistOneIsoExceptionalIdealModule` identifies `𝒪(1)` on the blowup with its exceptional ideal module, the inverse image of `I`. This is part (3) of Tag 02OS and requires no extra assumptions on the base or the centre.

The standard affine charts cover the blowup by `iSup_chartOpen_eq_top`. The local comparison on each chart is to take a coefficient relative to the twisting section and multiply it by the exceptional generator. For chart overlaps over different affine base opens, refine by affine opens of the intersection of those base opens. The two local comparisons restrict to the corresponding comparisons on the smaller base; they agree there by the same-base calculation. The sheaf property yields `chartEquiv_agree` on the original overlap. `twistOneLocalEquiv` packages covering, restriction, and agreement, and gluing then gives the global isomorphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02OS](https://stacks.math.columbia.edu/tag/02OS) | `twistOneIsoExceptionalIdealModule` | part (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 19.4.1 | `twistOneIsoExceptionalIdealModule` | (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/TwistOneExceptionalIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
