# Exactness of restriction to a slice

Module `StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous functor `F` between sites and a morphism of sheaves of rings `φ`, the pushforward `SheafOfModules.pushforward φ` is additive (`pushforward_additive`) and preserves monomorphisms (`pushforward_preservesMonomorphisms`), both checked on sections; `overMap_additive` gives additivity of the comparison `overMap R g` between two slices.

On a site whose category has binary products, restriction `overFunctor R x` to the slice over `x` is a left adjoint (`overFunctor_isLeftAdjoint`) and preserves monomorphisms. With sheafification and `WEqualsLocallyBijective` for abelian groups on `J` and on `J.over x`, it therefore preserves homology (`overFunctor_preservesHomology`), finite limits and finite colimits (`overFunctor_preservesFiniteLimits`, `overFunctor_preservesFiniteColimits`).

`overFunctorMapHomologicalComplex` is the natural isomorphism saying that restricting a complex to the slice over `y` and then along `g : x ⟶ y` is restricting it to the slice over `x`.

The module docstring also lists results on homotopies, on monomorphisms for `overMap` and on short exact sequences that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/OverFunctorExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 9 are kept. The 3 left out are not needed by the results for which the extract is made: `SheafOfModules.overFunctorMapHomotopy`, `SheafOfModules.overMap_preservesMonomorphisms`, `SheafOfModules.shortExact_map_overFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
