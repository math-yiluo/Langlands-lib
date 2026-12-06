# Gluing local maps and isomorphisms of module sheaves

Module `StacksFrontier.AlgebraicGeometry.ChartTransNonNested.Glue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let M, N be presheaves of modules over a presheaf of rings 𝒪 on a space X, and let fᵢ be local module maps (`LocalModuleHom`, from an imported file) on opens Uᵢ that agree on every open contained in two members. If N is a sheaf, `LocalModuleHom.glueLE` gives a local map over any open W ≤ ⨆ᵢ Uᵢ. For a section on V ≤ W, restrict it to V ⊓ Uᵢ, apply fᵢ, and glue the compatible sections of N (`gluedValueLE`). Linearity and naturality under restriction follow by equality on this cover; `glueLE_app_of_le` recovers fᵢ over an open contained in W and Uᵢ. `eq_of_eq_on_cover` shows that two local maps into a sheaf on W are equal when they agree over every open contained in W and in a member of a family covering W.

`LocalModuleEquiv` is the structure of a local isomorphism on an open: a linear equivalence on sections over each smaller open, compatible with restriction; it has `symm` and `trans`. If local isomorphisms agree on overlaps, so do their inverses (`symm_app_eq`). When M and N are both sheaves, gluing both directions gives `LocalModuleEquiv.glueLE`; the two composites are identities by the cover comparison, and `LocalModuleEquiv.glueLE_app_of_le` recovers the given isomorphism over a member. The family need only cover the open W, and its index type lies in the universe of X.

The module docstring also lists a lemma on the inverse of the glued isomorphism over a member, which the file does not contain; `gluedSymmHom_app_of_le` gives that statement for the inverse local map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartTransNonNested/Glue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 41 are kept. The 1 left out are not needed by the results for which the extract is made: `TopCat.Sheaf.LocalModuleEquiv.glueLE_symm_app_of_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
