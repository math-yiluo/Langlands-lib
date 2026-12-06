# Cohomology of derived coextension as Ext

Module `StacksFrontier.RingTheory.Dualizing.TrivialDualityRing.Ext`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map of commutative rings `f : A →+* B` in one universe, `Dualizing.homologyExtComparison_nonempty` identifies the cohomology of a right derived coextension functor with Ext from `B` over `A`, in every integer degree. Here `RF : D(A) ⥤ D(B)` is any functor with a unit `α` making it a right derived functor of coextension of scalars, in any model of the derived categories; the result is a `Dualizing.HomologyExtComparison f RF α`. The equivalence is linear over `A`, natural in the derived input, and normalized by the class of the adjunction unit at `1 ∈ B`.

The free rank-one module over `B` in a single degree corepresents cohomology; the derived adjunction moves this source to the restricted `A`-module. `Dualizing.derivedCoextendScalarsHomologyLinearEquivExt` (Tag 0A71) chooses such a comparison.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A71](https://stacks.math.columbia.edu/tag/0A71) | `derivedCoextendScalarsHomologyLinearEquivExt` | cohomology as Ext, for an arbitrary right derived functor RF of coextension of scalars; the data RF, alpha is discharged by AnyModel.derivedHom with AnyModel.derivedHomUnit, giving the unconditional derivedHomHomologyLinearEquivExt |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/TrivialDualityRing/Ext.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
