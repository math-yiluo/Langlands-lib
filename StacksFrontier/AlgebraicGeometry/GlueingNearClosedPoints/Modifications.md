# Modifications at a closed point and its local scheme

Module `StacksFrontier.AlgebraicGeometry.GlueingNearClosedPoints.Modifications`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let s be a closed point of S with quasi-compact complement inclusion U → S. The objects considered over S are morphisms of finite presentation restricting to isomorphisms over U. Over `Spec 𝒪_{S, s}` the corresponding condition is to be an isomorphism over the preimage of U. The functor `finitePresentationAwayBaseChange` is base change from the former category to the latter (well defined by `isFinitePresentationAway_pullback`, for any base change), and `finitePresentationAwayBaseChange_isEquivalence` proves it is an equivalence (Tag 0B3X).

The proof uses the gluing equivalence for schemes of finite presentation (Tag 0BPA). After imposing the isomorphism condition, the object over U is isomorphic to the identity and the gluing isomorphism identifies the punctured restriction with the identity there. Projection to the local component is fully faithful, since the other part of a morphism is forced, and essentially surjective, since a local modification provides its own identification on the punctured spectrum. The resulting equivalence has the stated base change as underlying functor.

The identification of the preimage of U with the punctured spectrum, announced in the module docstring, is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B3X](https://stacks.math.columbia.edu/tag/0B3X) | `finitePresentationAwayBaseChange_isEquivalence` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GlueingNearClosedPoints/Modifications.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 21 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.GlueingNearPoint.isIso_pullback_snd`, `AlgebraicGeometry.GlueingNearPoint.preimage_puncturedOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
