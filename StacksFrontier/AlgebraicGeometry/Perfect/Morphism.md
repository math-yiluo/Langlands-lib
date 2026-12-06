# Perfect morphisms of schemes

Module `StacksFrontier.AlgebraicGeometry.Perfect.Morphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.Perfect f` is a proposition-valued class for a morphism of schemes `f : X ⟶ S`, extending `LocallyOfFiniteType f`. Its field `perfect_appLE` requires that, for every affine open `V ⊆ S` and every affine open `U ⊆ f ⁻¹ᵁ V`, the induced ring map `Γ(S, V) ⟶ Γ(X, U)` (`f.appLE V U`) be perfect: `RingHom.IsPerfectRingMap` holds for the algebra structure it defines, with respect to every `CertifiedDerivedTensoring` on `Γ(S, V)`, since the library has no canonical derived tensor product. `AlgebraicGeometry.perfect_iff` unfolds the class.

This is condition (2) of Stacks Tag 0686, by which Tag 0687 defines perfectness. Condition (1), the existence of affine open coverings with the same property, and the equivalence of the two conditions are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0687](https://stacks.math.columbia.edu/tag/0687) | `Perfect` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/Morphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
