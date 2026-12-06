# Base change of syntomic algebras

Module `StacksFrontier.RingTheory.Syntomic.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.IsPushout.syntomic` (Stacks 00SN): if `R → S` is syntomic and `S'` is a base change of `S` along an arbitrary ring map `R → R'`, given as a pushout square `Algebra.IsPushout R S R' S'` (so any model of `R' ⊗_R S`), then `R' → S'` is syntomic. Nothing is assumed about `R → R'`.

Flatness and finite presentation pass to `S'` along the isomorphism `S' ≅ R' ⊗_R S`. For the fibres, let `p'` be a prime of `R'` over a prime `p` of `R`. In the namespace `Syntomic.BaseChange`, `fiberMap` is the comparison map `κ(p) ⊗_R S → κ(p') ⊗_{R'} S'`, compatible with `κ(p) → κ(p')` and with `S → S'` (`fiberMap_algebraMap_residueField`, `fiberMap_algebraMap`); `fiberAlgebra`, `fiberAlgebraOfBase` and the `isScalarTower_…` lemmas record the resulting algebra structures. `isPushout_fiber` shows that the fibre at `p'` is the base change of the fibre at `p` along `κ(p) → κ(p')`, and `Algebra.IsPushout.isLocalCompleteIntersection_iff` shows that being a local complete intersection is unchanged by such a field extension.

The module docstring also announces that being syntomic descends along a faithfully flat `R → R'`; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00SN](https://stacks.math.columbia.edu/tag/00SN) | `Algebra.IsPushout.syntomic` | The base change is an arbitrary pushout square `Algebra.IsPushout R S R' S'`, the square `RingHom.IsStableUnderBaseChange` quantifies over and the orientation of Mathlib's `Algebra.IsPushout.isIntegral`; the source's literal `S' = S ⊗_R R'` is `TensorProduct.isPushout`. Nothing is assumed about `R → R'`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Syntomic/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 14 are kept. The 2 left out are not needed by the results for which the extract is made: `Algebra.IsPushout.syntomic_iff`, `Syntomic.BaseChange.syntomic_of_syntomic_baseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
