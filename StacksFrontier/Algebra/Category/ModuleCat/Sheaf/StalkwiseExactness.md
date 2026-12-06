# Exactness of sheaves of modules on a space is stalkwise

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a topological space and `O` a sheaf of rings on `X`. The file shows that the stalk functor `stalkFunctor O x`, sending a sheaf of `O`-modules to its stalk as an `O_x`-module, preserves finite limits, and that exactness, monomorphy, epimorphy and short exactness of sheaves of `O`-modules can all be tested on stalks.

## Main definitions and results

- `stalkMap_germ`: the stalk map of `f : M ⟶ N` sends the germ of a section `s` over `U ∋ x` to the germ of `f(s)`.
- `toTopSheaf`: the forgetful functor `SheafOfModules.toSheaf O`, with its target written as `TopCat.Sheaf AddCommGrpCat X`; instances record that it is faithful, additive and preserves finite limits and finite colimits.
- `stalkFunctorCompForget₂`: the abelian group underlying the stalk module is Mathlib's abelian-group stalk of the underlying sheaf, by the identity isomorphism.
- `stalkFunctor_preservesFiniteLimits` (instance): the stalk functor preserves finite limits. Preservation of colimits, `stalkFunctor_preservesColimits`, comes from an imported file; together they make the stalk functor exact.
- `AlgebraicGeometry.SheafOfModules.exact_iff_stalkFunctor_map_exact`: a short complex of sheaves of `O`-modules is exact iff its complex of stalk modules is exact at every point.
- `mono_iff_injective_stalkMap`, `epi_iff_surjective_stalkMap`: a morphism is mono or epi iff it is injective or surjective on every stalk, respectively.
- `shortExact_iff_stalkFunctor_map_shortExact`: short exactness is stalkwise.

## Proofs

Exactness is transported along the faithful exact functor `toTopSheaf` to Mathlib's stalkwise exactness theorem for sheaves of abelian groups on a space, then back to stalk modules through `stalkFunctorCompForget₂`. Mono and epi are the exactness of `0 → M → N` and `M → N → 0`.

## Watch for

- Only sheaves of modules on a topological space (the site `Opens X`) are treated, not general sites. The module docstring also lists a separate isomorphism criterion; it is not stated here.
- The space, the sheaf of rings and the modules all live in one universe `u`, as Mathlib's module structure on stalks requires.
- `toTopSheaf` is the same functor as `SheafOfModules.toSheaf`; it exists because `TopCat.Sheaf` and `Sheaf (Opens.grothendieckTopology X)` carry different `Category` instances.

## References

Tag 01AG, Tag 007T.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkwiseExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
