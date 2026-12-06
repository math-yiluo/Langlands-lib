# When the derived-Hom base-change map is invertible

Module `StacksFrontier.Homology.HomComplex.RHom.BaseChange.Invertibility`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map of commutative rings and a supplied total left-derived extension of scalars F, the canonical comparison F(RHom_R(K,M)) → RHom_A(FK,FM) (`derivedHomBaseChange`) is invertible in four cases (`isIso_derivedHomBaseChange`, Stacks 0A6A): K is perfect; A is perfect as an R-module; the ring map is flat, K is pseudo-coherent and M is bounded below; or A has finite Tor dimension over R, K is pseudo-coherent and M is bounded below. In the last case the Tor bound is encoded by uniform vanishing below a bound after derived tensor with modules placed in degree zero, in the lifted scalar model. The proof transports `K`, `M` and A (in degree 0) to the lifted ring `ULift R`, where in each case the derived tensor–Hom map `derivedTensorHomDiagonal` is invertible by `isIso_derivedTensorHomDiagonal`; the private lemmas then identify this map, through the unit comparison on K-flat models, with the base-change map (via `isIso_derivedHomBaseChange_iff_model`). It is a statement about the particular base-change map, not just an abstract isomorphism of its endpoints.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0E1V](https://stacks.math.columbia.edu/tag/0E1V) | `isIso_derivedHomBaseChange` | invertibility of the base-change map in each of the four cases |
| [0A6A](https://stacks.math.columbia.edu/tag/0A6A) | `isIso_derivedHomBaseChange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/RHom/BaseChange/Invertibility.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 18 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.DerivedHom.BaseChangeIso.instIsLeftAdjointModuleCatExtendScalars_stacksFrontier_3`, `Stacks.DerivedHom.BaseChangeIso.instIsLeftAdjointModuleCatExtendScalars_stacksFrontier_4`, `Stacks.DerivedHom.BaseChangeIso.instIsLeftAdjointModuleCatRestrictScalars_stacksFrontier_4`, `Stacks.DerivedHom.BaseChangeIso.instIsLeftAdjointModuleCatRestrictScalars_stacksFrontier_5`, `Stacks.DerivedHom.BaseChangeIso.instIsRightAdjointModuleCatRestrictScalars_stacksFrontier_4`, `Stacks.DerivedHom.BaseChangeIso.instIsRightAdjointModuleCatRestrictScalars_stacksFrontier_5`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
