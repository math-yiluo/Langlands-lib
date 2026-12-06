# Finite sections of quasi-coherent modules on affine opens

Module `StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be any scheme (no Noetherian hypothesis) and F an `𝒪_X`-module.

`finite_sections` (Tag 01PB): if F is quasi-coherent of finite type and U is an affine open, then `Γ(F, U)` is a finite `Γ(X, U)`-module. `finite_specModule` gives the same for the module `specModule F hU` read on `Spec Γ(X, U)`. Hence `isFiniteTildeOn` and `forall_isFiniteTildeOn_of_isQuasicoherent_isFiniteType`: such an F satisfies `IsFiniteTildeOn` at every affine open, which is the implication (2) ⇒ (4) of Tag 01XZ.

Supporting constructions:

- `overFunctorUnitIso`: the equivalence between modules on the slice site over V and modules on the open subscheme V sends the structure sheaf to the structure sheaf. With it, `generatingSectionsOfOver` turns generating sections of `F.over V` into generating sections of F restricted to V, with the same index type (`generatingSectionsOfOver_I`).
- `restrictLEIso` and `generatingSectionsRestrictLE`: generating sections on V restrict to any open W ≤ V, again with the same index type (`generatingSectionsRestrictLE_I`).
- `exists_generatingSections_of_isFiniteType`: if F is of finite type, each point has an open neighbourhood on which F has finitely many generating sections.
- `specRestrictIso` and `specSectionsEquiv`: for any F and affine U, a `Γ(X, U)`-linear isomorphism `specModule F hU ≃ Γ(F, U)`.
- `finite_sections_of_generatingSections`: for quasi-coherent F and affine V, finitely many generating sections on V make `Γ(F, V)` finite.

Proof of `finite_sections`: every point of U has a basic open `D(g)`, g ∈ Γ(X, U), inside a neighbourhood with finitely many generating sections, so `Γ(F, D(g))` is finite. These g generate the unit ideal, `Γ(F, D(g))` is the localization of `Γ(F, U)` at g, and finiteness of modules is local.

The module docstring also lists, among the main results, that F restricted to U has a finite family of generating sections; that statement is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentFinite/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CoherentFinite.exists_finite_generatingSections_restrict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
