# The comparison map at the structure sheaf

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.PullbackComparisonStructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y have derived pushforward preserving quasi-coherent cohomology and let a be its supplied right adjoint on D_QCoh, at the locally small models. Given a pullback cotensorator α for which the induced projection-formula maps are isomorphisms, and a natural right unitor ρ : (−) ⊗ᴸ 𝒪_Y ≅ Id, `Stacks.Duality.compareWithPullback` constructs Lf*K ⊗ᴸ a(𝒪_Y) → a(K). It evaluates the two-variable comparison at the structure sheaf in degree zero, then composes with a applied to ρ_K. It defines a morphism rather than asserting that it is an isomorphism. The module docstring also announces its naturality in K and the same map for the twisted inverse image; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A9S](https://stacks.math.columbia.edu/tag/0A9S) | `compareWithPullback` | variant: the map for an arbitrary cotensorator α, right adjoint a and unitor ρ; the tag is Stacks.Duality.qcqsCompareWithPullback |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/PullbackComparisonStructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.compareWithPullback_naturality`, `Stacks.Duality.twistedInverseImageCompareWithPullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
