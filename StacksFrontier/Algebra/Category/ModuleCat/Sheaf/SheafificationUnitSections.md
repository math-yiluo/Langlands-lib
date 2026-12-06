# Injectivity and surjectivity of the sheafification unit on sections

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationUnitSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `α : R₀ ⟶ R` be a locally bijective map from a ring presheaf to a ring sheaf on `(C,J)`. Assume weak sheafification of abelian-group presheaves and that the maps it inverts are the locally bijective maps, in the module universe. Write `η_M` for the module sheafification unit.

For a locally bijective map `u` from a presheaf of `R₀`-modules `M` into an `R`-module sheaf `N` with scalars restricted, `Stacks.PresheafOfModules.sheafificationIsoOfIsLocallyBijective_hom_sheafifyUnit` computes the comparison isomorphism `e : M^# ≅ N` by `e(η_M(s)) = u(s)`. It follows that injectivity and surjectivity over any fixed object are equivalent for `u` and `η_M`, separately (`surjective_sheafifyUnit_app_of_surjective`, `surjective_app_of_surjective_sheafifyUnit_app`, `injective_sheafifyUnit_app_of_injective`, `injective_app_of_injective_sheafifyUnit_app`); `bijective_sheafifyUnit_app_iff` combines them.

For a locally bijective map of presheaves `w : M ⟶ M'`, `surjective_sheafifyUnit_app_of_isLocallyBijective` transfers surjectivity of the unit over a fixed object from `M` to `M'`. The theorem `bijective_sheafifyUnit_app_of_isLocallyBijective` transfers bijectivity when `w` itself is surjective on sections there. These follow by naturality of the units and invertibility of the sheafification of `w`; the additional surjectivity allows any two sections of `M'` to be lifted for the injectivity argument. The module docstring says that surjectivity of the unit transfers in either direction along `w`; the file proves only the direction from `M` to `M'`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafificationUnitSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
