# Restriction of K-injective complexes to an open subspace

Module `StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.RestrictionOfKInjectives`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, O a sheaf of rings on X (`RingCat`-valued, no commutativity needed) and U an open subset, with the adjunction j_! ⊣ j^* of `ExtensionByZeroModules` between sheaves of O|_U-modules on U and sheaves of O-modules on X. The instance `ExtensionByZeroModules.isKInjective_jStar` states that for a K-injective complex I of O-modules the restriction j^*I, computed degreewise by `jStar`, is a K-injective complex of O|_U-modules (Tag 08BS). The proof applies the general fact that the right adjoint of an exact functor preserves K-injective complexes (Tag 08BJ) to j^* with left adjoint j_!.

The module docstring also announces that restriction preserves injective objects; the file does not contain that statement.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08BS](https://stacks.math.columbia.edu/tag/08BS) | `isKInjective_jStar` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ExtensionByZero/RestrictionOfKInjectives.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `ExtensionByZeroModules.preservesInjectiveObjects_jStar`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
