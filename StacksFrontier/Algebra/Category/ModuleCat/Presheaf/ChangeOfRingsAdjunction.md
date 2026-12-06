# Change of rings for presheaves of modules is left adjoint to restriction

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.ChangeOfRingsAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `θ : O₁ ⟶ O₂` of presheaves of commutative rings on a category `C`, `Stacks.PresheafOfModules.ChangeOfRings.PMod` denotes presheaves of modules over the underlying presheaf of rings. The functor `restrictScalars θ` restricts scalars pointwise along `θ`.

`changeOfRingsObj θ G` has value `O₂(X) ⊗[O₁(X)] G(X)` at `X`, with restriction `a ⊗ x ↦ O₂(f)(a) ⊗ G(f)(x)` for `f : X ⟶ Y` in `Cᵒᵖ`. The functor `changeOfRings θ` sends a module-presheaf morphism to its pointwise extension of scalars.

`homEquivCore` identifies maps `O₂ ⊗[O₁] G ⟶ F` of `O₂`-modules with maps from `G` to the restriction of `F`. One direction sends a map `ψ` to `x ↦ ψ_X(1 ⊗ x)`; the inverse sends `φ` to `a ⊗ x ↦ a • φ_X(x)`. Objectwise these are the two directions of the extension–restriction of scalars bijection; the file builds them directly on pure tensors (`unitHom`, `counitHom`), and checks on sections and pure tensors prove they respect restriction, are mutually inverse, and are natural in both module presheaves. This gives `changeOfRingsAdjunction`; `changeOfRingsAdjunction_unit_app_apply` computes its unit as `x ↦ 1 ⊗ x`.

The construction assumes no Grothendieck topology or sheaf condition. The underlying presheaf of rings is also available here through the exported name `ringPresheaf`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03CU](https://stacks.math.columbia.edu/tag/03CU) | `homEquivCore` | the canonical bijection of Hom-sets |
| [03CU](https://stacks.math.columbia.edu/tag/03CU) | `changeOfRingsAdjunction` | the adjunction: restriction and change of rings are adjoint |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/ChangeOfRingsAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 33 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction_unit_app`, `Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction_unit_app_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
