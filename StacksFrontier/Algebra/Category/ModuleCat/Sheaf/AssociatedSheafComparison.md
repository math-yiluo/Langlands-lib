# The sheaf associated to a module and its global-sections adjunction

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed space, `R` a commutative ring and `α : R → Γ(X,𝒪_X)` a ring homomorphism. `Stacks.AssociatedSheaf.globalSectionsMap` sends the constant presheaf of rings with value `R` to the structure sheaf by composing `α` with restrictions. For an `R`-module `M`, `associatedPresheaf` is the presheaf `U ↦ 𝒪_X(U) ⊗[R] M` obtained by extending scalars from the constant presheaf with value `M`. `associatedSheaf` is its sheafification, and `associatedSheafFunctor` makes this construction functorial.

`Stacks.AssociatedSheaf.associatedSheafAdjunction` identifies morphisms from the associated sheaf of `M` to a sheaf `G` with `R`-linear maps `M → Γ(X,G)`, where the action on global sections is restricted along `α` (`globalSectionsFunctor`). This is the composite of the constant-presheaf adjunction, the presheaf change-of-rings adjunction, and the module sheafification adjunction. The first adjunction, `constantModuleAdjunction`, identifies a morphism from a constant presheaf with its component on the whole space; all other components are determined by restriction.

## Watch for

The space and the base ring are in universe `u`. For modules in universe `v`, the associated sheaf has sections in `max u v`; the adjunction uses modules in `max u v` as well. The module docstring also describes the one-point ringed space `({*}, R)`, the morphism `π : X ⟶ ({*}, R)`, formulas for the unit of the adjunction, pushforward along `π` and the comparison of pullback along `π` with the associated sheaf; none of these is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01BH](https://stacks.math.columbia.edu/tag/01BH) | `associatedSheafAdjunction` | Mor(ℱ_M, 𝒢) = Hom_R(M, Γ(X,𝒢)) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/AssociatedSheafComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 63 declarations of the source file 19 are kept. The 44 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
