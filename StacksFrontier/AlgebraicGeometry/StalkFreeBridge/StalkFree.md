# Free stalks of locally free module sheaves

Module `StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules M on a scheme X, in the namespace `Stacks.StalkFreeBridge`:

- `nonempty_stalkLinearEquiv`: if G is a family of generating sections of `M.over U` whose map `free G.I ⟶ M.over U` is an isomorphism, then at every point x ∈ U there is an 𝒪_{X,x}-linear equivalence `M_x ≃ₗ (G.I →₀ 𝒪_{X,x})`. The slice generators give a trivialization of M on U, and the stalk comparison of Tag 01C9 for such trivializations gives the equivalence.
- `nonempty_stalkLinearEquiv_of_isLocallyFreeData` and `nonempty_stalkBasis_of_isLocallyFreeData`: the same for the i-th member of locally free local generators data q at a point of `q.X i`, the second as a basis of the stalk indexed by `(q.generators i).I`.
- `freeAndFinite_stalk_of_isFiniteLocallyFree`: if M is finite locally free (`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`), every stalk is a free and finite 𝒪_{X,x}-module; pick a member of the cover containing x and use the basis, whose index type is finite.
- `finiteLocallyFree_isFiniteLocallyFree` and `isFiniteLocallyFree_of_finiteLocallyFree` pass between that class and `Stacks.FiniteLocallyFree.IsFiniteLocallyFree`, which has the same definition.

The module docstring also announces freeness of the stalks of an arbitrary locally free sheaf and results towards Tag 05P2 on finiteness of the rank, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StalkFreeBridge/StalkFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 7 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.StalkFreeBridge.coversTop_subtype_nonempty`, `Stacks.StalkFreeBridge.dropEmpty`, `Stacks.StalkFreeBridge.finite_index_of_isLocallyFreeData`, `Stacks.StalkFreeBridge.free_stalk_of_isLocallyFree`, `Stacks.StalkFreeBridge.free_stalk_of_isLocallyFreeData`, `Stacks.StalkFreeBridge.isFiniteLocallyFree_of_isLocallyFree_of_finite_stalk`, `Stacks.StalkFreeBridge.isFiniteType_dropEmpty`, `Stacks.StalkFreeBridge.isLocallyFreeData_dropEmpty`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
