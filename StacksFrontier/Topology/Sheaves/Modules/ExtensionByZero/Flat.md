# Flatness of the extension by zero of the structure sheaf

Module `StacksFrontier.Topology.Sheaves.Modules.ExtensionByZero.Flat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of commutative rings on a topological space X, U ⊆ X open with inclusion j, and j_! the extension by zero of sheaves of modules from U to X. The file proves that j_!(O|_U) is flat and deduces that every sheaf of O-modules is a quotient of a flat one. Flatness is `IsFlat`: tensoring with the sheaf is an exact functor on sheaves of modules.

## Main definitions and results

- `ExtensionByZeroModules.jShriekUnitToUnit`: for a sheaf of rings O, the morphism j_!(O|_U) → O, the counit of the adjunction j_! ⊣ j^* at O.
- `ExtensionByZeroModules.isIso_stalk_jShriekUnitToUnit`: at x ∈ U it induces an isomorphism of stalks of abelian groups. By the triangle identity j^* of the counit is a split epimorphism with invertible section, and the stalk of j^* of a morphism at x is the stalk of the morphism at x.
- `ExtensionByZeroModules.jShriekUnitStalkLEquiv`: for x ∈ U, an Oₓ-linear isomorphism between the stalk of j_!(O|_U) at x and Oₓ.
- `AlgebraicGeometry.SheafOfModules.flat_stalk_of_linearEquiv_ringCatStalk`: for a presheaf of commutative rings R and a presheaf of modules M over it, a stalk Mₓ isomorphic to Rₓ, linearly over the stalk of R taken as a presheaf of rings, is flat over the stalk of R taken as a presheaf of commutative rings. The two scalar rings are identified by a ring isomorphism compatible with the actions.
- `AlgebraicGeometry.SheafOfModules.isFlat_jShriek_unit` (Tag 05NH): j_!(O|_U) is flat. By the stalkwise criterion `isFlat_iff_stalk_flat`, it suffices that every stalk is flat: off U the stalk is zero, and at a point of U it is free of rank one.
- `Stacks.SheafOfModules.exists_epi_from_flat` (Tag 05NI, part (2)): every sheaf of O-modules F admits an epimorphism P → F with P flat. P is the coproduct of sheaves j_{U!}(O|_U) that covers F, and a coproduct of flat sheaves is flat.

## Watch for

The definitions on the stalk of j_!(O|_U) take a sheaf of rings O; the flatness results take a sheaf of commutative rings and apply them to its underlying sheaf of rings. Local instances provide sheafification of abelian presheaves on the opens of X. The space, the rings and the modules lie in one universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05NH](https://stacks.math.columbia.edu/tag/05NH) | `isFlat_jShriek_unit` |  |
| [05NI](https://stacks.math.columbia.edu/tag/05NI) | `exists_epi_from_flat` | part (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/ExtensionByZero/Flat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
