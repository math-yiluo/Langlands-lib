# Coextension of scalars on presheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.RestrictScalarsCoextension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : O → O'` be a map of presheaves of rings on `C`, with category, rings and module sections in the common universe used here. The rings need not be commutative and the modules are left modules. For a presheaf `F` of `O`-modules, `Stacks.PresheafOfModules.CoextendScalars.coextObj φ F` has sections over `U` equal to the `O|_U`-linear maps `O'|_U → F|_U` on the slice `C/U`. The `O'(U)`-action is precomposition with right multiplication: locally `(a' • ψ)(b') = ψ(b'a')`, with `a'` restricted as necessary. The restriction of a section is pullback along the corresponding functor of slices, using the comparison isomorphisms `overRestrictIso`. The maps `coextFunMap` act by postcomposition in `F`.

For a presheaf `G` of `O'`-modules, `Stacks.PresheafOfModules.CoextendScalars.homEquiv` gives the bijection between `O`-linear maps from the restriction of `G` to `F` and `O'`-linear maps `G → coextObj φ F`. The forward transpose `homEquivForward` of `α` sends `g` to the family `a' ↦ α(a' • g)` on the slice, with `g` restricted to each member. The reverse transpose `homEquivInverse` evaluates at `1` in the component at the identity slice object. Naturality under restriction and linearity prove that these maps are inverse. The module docstring also announces the coextension functor and the adjunction between restriction and coextension of scalars (Tag 0932, for presheaves); they are not in this file.

References: Tags 0932 and 08YP (the ring case).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/RestrictScalarsCoextension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 90 declarations of the source file 85 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.PresheafOfModules.CoextendScalars.coextendScalars`, `Stacks.PresheafOfModules.CoextendScalars.homEquiv_naturality_left_symm`, `Stacks.PresheafOfModules.CoextendScalars.homEquiv_naturality_right`, `Stacks.PresheafOfModules.CoextendScalars.restrictScalars_coextendScalars_adjunction`, `Stacks.PresheafOfModules.CoextendScalars.restrictionOfScalars`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
