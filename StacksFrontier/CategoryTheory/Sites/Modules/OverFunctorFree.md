# Free sheaves under restriction to slices

Module `StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R : Sheaf J RingCat.{u}` be a sheaf of rings on a site `C`; modules are at the ring universe `u`. `overFunctorUnitIso` identifies the restriction `(overFunctor R x).obj (unit R)` of the unit module to the slice over `x` with `unit (R.over x)`; it is `Iso.refl`, since restriction only reindexes sections. A free sheaf on an index type `I` is a coproduct of units, and restriction is a left adjoint, so `overFunctorFreeIso` gives `free I ≅ (overFunctor R x).obj (free I)` over `R.over x`, by `mapFreeIso`; this needs binary products in `C` and sheafification with `WEqualsLocallyBijective` for abelian groups on `J` and `J.over x`.

`overMapFreeIso` is the analogous isomorphism `free I ≅ (overMap R f).obj (free I)` for the functor induced by `f : x ⟶ y` between slices (assuming pullbacks in `C` and the sheafification instances on both slices), built from Mathlib's `overMapUnitIso`. `ιFree_overMapFreeIso_hom` and `ιFree_overMapFreeIso_hom'` compute it on each coproduct inclusion, with and without the inverse unit isomorphism written out.

The module docstring also lists the inclusion lemma for `overFunctorFreeIso`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/OverFunctorFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 9 are kept. The 4 left out are not needed by the results for which the extract is made: `SheafOfModules.ιFree_overFunctorFreeIso_hom`, `SheafOfModules.ιFree_overFunctorFreeIso_hom'`, `SheafOfModules.ιFree_overFunctorFreeIso_hom'_assoc`, `SheafOfModules.ιFree_overFunctorFreeIso_hom_assoc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
