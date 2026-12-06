# Abstract extension of scalars as sheafified tensor product

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be a small site in universe `u` with topology `J` and `θ : A₁ ⟶ A₂` a morphism of presheaves of commutative rings in that universe. Assume their underlying ring presheaves are sheaves and that abelian group presheaves admit weak sheafification with weak equivalences the locally bijective maps.

`Stacks.SheafOfModules.ChangeOfRings.extendScalarsIsoTensor` identifies extension of scalars defined as pullback along the identity of the site with the functor obtained by sheafifying `U ↦ A₂(U) ⊗[A₁(U)] M(U)`. The two functors are left adjoint to the same restriction of scalars; uniqueness of left adjoints gives the natural isomorphism. There is no flatness hypothesis. The module docstring also announces that restriction of scalars is exact and preserves and reflects short exact sequences; those statements are not in this file.

Reference: Stacks Project, Tag 03CZ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ChangeOfRingsExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.ChangeOfRings.exactFunctor_restrictScalars`, `Stacks.SheafOfModules.ChangeOfRings.shortExact_map_restrictScalars`, `Stacks.SheafOfModules.ChangeOfRings.shortExact_map_restrictScalars_iff`, `Stacks.SheafOfModules.ChangeOfRings.shortExact_of_shortExact_map_restrictScalars`, `Stacks.SheafOfModules.ChangeOfRings.unit_comp_restrictScalars_map_extendScalarsIsoTensor_hom_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
