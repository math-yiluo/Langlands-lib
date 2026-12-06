# Direct sums and twisted inverse image for perfect proper maps

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.RightAdjointDirectSumsUnconditional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be perfect and proper between Noetherian schemes, with derived categories at the locally small models. `Stacks.Duality.isCompactObject_quasiCoherentDerivedPushforward_of_perfect_proper` proves that Rf_* preserves compact objects in D_QCoh: compact objects are perfect, perfect proper pushforward preserves perfectness, and perfect objects are compact in the target. Since D_QCoh(X) is compactly generated, the adjunction then gives `Stacks.Duality.preservesCoproducts_twistedInverseImage_of_perfect_proper`: the right adjoint f^× preserves direct sums indexed by types in the universe of X and Y.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A9R](https://stacks.math.columbia.edu/tag/0A9R) | `preservesCoproducts_twistedInverseImage_of_perfect_proper` | a = f^× commutes with direct sums indexed by every type J in the universe of X and Y, the universe of the hom-sets of D_QCoh |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 4.8.1 | `isCompactObject_quasiCoherentDerivedPushforward_of_perfect_proper` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/RightAdjointDirectSumsUnconditional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
