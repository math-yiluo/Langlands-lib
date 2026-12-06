# Sheafification on the opens of a space in a larger coefficient universe

Module `StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.RestrictionUnivLE`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space in `TopCat.{s}` and t a universe with `UnivLE.{s, t}`.

## Main result

- `hasSheafify_opens`: the instance `HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{t}`: presheaves of abelian groups in universe t on the opens of X can be sheafified. It is `Stacks.SheafOfModules.coefficientSheafification` at the site of opens of X.

## Watch for

The instance is a restatement, made because instance search does not find the general one when the coefficient universe is written as `max s t`: another instance, `Stacks.CotangentComplex.hasSheafifyAddCommGrpCat`, of shape `AddCommGrpCat.{max u v w}`, leads to an unsolvable universe constraint. Stated with a universe variable t of its own, the search succeeds.

The module docstring announces the inverse image of abelian sheaves along the inclusion of a subset at a coefficient universe independent of the space, with its properties; the file holds none of it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/RestrictionUnivLE.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.Topology.enoughInjectives_sheafOpens`, `Stacks.Topology.hasExt_sheafOpens`, `Stacks.Topology.hasInjectiveResolutions_sheafOpens`, `Stacks.Topology.isContinuous_opensMap_subsetInclusion`, `Stacks.Topology.isGrothendieckAbelian_sheafOpens`, `Stacks.Topology.preservesFiniteLimits_restrictionFunctorUnivLE`, `Stacks.Topology.preservesInjectiveObjects_subsetPushforward`, `Stacks.Topology.restrictionFunctorUnivLE`, `Stacks.Topology.restrictionFunctorUnivLE_eq_pullback`, `Stacks.Topology.restrictionFunctorUnivLE_eq_restrictionFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
