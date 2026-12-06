# A conditional tensor comparison for a right adjoint to derived pushforward

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.PullbackComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y have derived pushforward preserving quasi-coherent cohomology; the derived categories are the locally small models. Supply a natural cotensorator for Lf^*, from pullback of the derived tensor to the tensor of pullbacks. The definition `quasiCoherentDerivedTensorSwap` expresses tensor on pairs with their order reversed for this construction. The map `projectionFormulaMap`, from K ⊗ᴸ Rf_*E to Rf_*(Lf^*K ⊗ᴸ E), is the adjoint transpose of the cotensorator followed by the pullback-pushforward counit on the E factor.

Given invertibility of these projection-formula maps and an explicit adjunction Rf_* ⊣ a, `compareWithPullbackTensor` defines Lf^*K ⊗ᴸ a(L) → a(K ⊗ᴸ L). Its adjoint transpose first uses the inverse projection formula and then tensors K with the counit Rf_*a(L) → L.

This is the two-variable construction related to Tag 0A9S. It does not prove projection-formula invertibility or existence of the right adjoint, and it does not specialize the construction to the structure sheaf. The module docstring also announces the same map for the twisted inverse image, the naturality of both maps, and the adjunction characterization of the comparison map; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A9S](https://stacks.math.columbia.edu/tag/0A9S) | `compareWithPullbackTensor` | variant: the two-variable map for an arbitrary cotensorator α and right adjoint a; the tag is Stacks.Duality.qcqsCompareWithPullback |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/PullbackComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 3 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
