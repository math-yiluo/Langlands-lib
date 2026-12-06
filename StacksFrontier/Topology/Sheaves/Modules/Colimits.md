# The stalk functor on sheaves of modules

Module `StacksFrontier.Topology.Sheaves.Modules.Colimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings O on the open-cover site of a topological space X and a point x ∈ X, the stalk of a sheaf of O-modules is a module over the stalk ring Oₓ, functorially, and this stalk functor preserves colimits.

In `AlgebraicGeometry.SheafOfModules`, `stalkObj` bundles the stalk of the underlying abelian sheaf as an Oₓ-module. `stalkMap` is the induced linear map, with scalar compatibility checked by representing both the scalar and the module element on a common neighborhood. These form `stalkFunctor`. The lemma `germ_hom_smul` is Mathlib's germ formula for the scalar action, germ(r • m) = germ r • germ m, written with the germ maps as bundled morphisms of abelian groups and of rings; it holds for any presheaf of modules.

`stalkFunctor_preservesColimits`, an instance, states `PreservesColimits (stalkFunctor O x)`: for every small diagram of sheaves of O-modules, the canonical map from the colimit of the stalks to the stalk of the colimit is an isomorphism of Oₓ-modules. The proof composes with the forgetful functor to abelian groups, which reflects colimits. After forgetting, the functor is the forgetful functor to sheaves of abelian groups followed by Mathlib's stalk functor of abelian sheaves. That forgetful functor preserves colimits because every sheaf of modules is, by the counit, the sheafification of its underlying presheaf, and sheafification followed by forgetting is isomorphic to forgetting to abelian presheaves followed by their sheafification, both of which preserve colimits.

`preservesColimitsOfSize_sheafification` records, for a sheaf of rings R on an arbitrary site with `HasWeakSheafify J AddCommGrpCat` and `J.WEqualsLocallyBijective AddCommGrpCat`, that the sheafification functor from presheaves of R-modules to sheaves preserves colimits of every size, being a left adjoint.

In the stalk results the space, rings and modules are in one universe u. The module docstring also describes colimits of sheaves of modules computed by sheafifying a presheaf cocone, and element-level forms of the stalk statement for ℕ-indexed colimits; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01AH](https://stacks.math.columbia.edu/tag/01AH) | `stalkFunctor_preservesColimits` | colimits_stalks |
| [01AH](https://stacks.math.columbia.edu/tag/01AH) | `SheafOfModules.instHasColimitsOfSizeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf` | colimits_exist |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.3.2 | `stalkFunctor_preservesColimits` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/Colimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 7 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.colimitSheafificationCocone`, `AlgebraicGeometry.SheafOfModules.exists_map_eq_zero_of_stalkMap_eq_zero`, `AlgebraicGeometry.SheafOfModules.exists_stalkMap_eq`, `AlgebraicGeometry.SheafOfModules.isColimitMapCoconeOfSequence`, `AlgebraicGeometry.SheafOfModules.isColimit_colimitSheafificationCocone`, `AlgebraicGeometry.SheafOfModules.preservesColimit_comp_stalkFunctor_forget`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
