# Ampleness under pullback along an embedding

Module `StacksFrontier.AlgebraicGeometry.NonvanishingPullback.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on X, `pullbackPowSection` pulls a section of a natural tensor power back along i : X′ → X and uses the isomorphism from pullback of the power to the power of the pullback. `sectionPullbackCompatible` shows that its nonvanishing open is the inverse image of the original open (Tag 0H78). `isAffineOfLeAffine` proves, for any invertible module on any scheme, that the nonvanishing open of a global section of a positive tensor power is affine whenever it is contained in an affine open, by the affine intersection theorem.

`isAmple_modulePullback` assumes L ample and i either an immersion or a topological embedding, with either i quasi-compact or X′ quasi-compact. It concludes ampleness of the pulled-back module given the nonvanishing basis property for L and the affine containment criterion on X′. The variant `isAmple_modulePullback'` discharges the latter using the proved affine containment theorem, but still assumes the nonvanishing basis property.

`amplePullbackGap_of_isBasisNonvanishing` derives the library's `Stacks.RelativeVeryAmple.AmplePullbackGap` from a uniform implication, for all schemes, from ampleness to the nonvanishing basis property. This file proves neither that implication nor the relative ampleness theorem that the module docstring announces.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.6.13.1 | `sectionPullbackCompatible` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingPullback/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.NonvanishingPullback.isRelativelyAmple_of_hasRelativeTwistImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
