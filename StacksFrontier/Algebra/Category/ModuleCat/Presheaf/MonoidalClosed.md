# The internal Hom of presheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.MonoidalClosed`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R₀` be a presheaf of commutative rings on a category `C`. For a presheaf of `R₀`-modules `M` and a presheaf of abelian groups `H`, `PresheafOfModules.coind M H` has sections over `U` given by additive natural transformations `M|_U → H|_U` on the slice `C/U`. A scalar acts by precomposition with multiplication by its restrictions. Restriction to a smaller slice is induced by composition with the corresponding functor of slices.

For a presheaf of `R₀`-modules `N`, `PresheafOfModules.ihom M N` is the subpresheaf of `coind M N.presheaf` consisting of transformations linear at every object in the slice (`PresheafOfModules.IsLinearSection`). The sections are compatible families on the slice, not simply linear maps `M(U) → N(U)`.

`PresheafOfModules.ihomHomEquiv` gives a bijection between maps `M ⊗ L → N` and maps `L → ihom M N`. Currying (`PresheafOfModules.curry`) sends `l ∈ L(U)` to the family `m ↦ α_V(m ⊗ l|_V)` for `V → U`; uncurrying (`PresheafOfModules.uncurry`) evaluates at the identity of `U` and extends by the tensor universal property. Naturality of the families and extensionality on pure tensors give inverse maps. The lemma `PresheafOfModules.curry_naturality_left` proves naturality in `L`.

The module docstring also announces that `coind M H` and `ihom M N` are sheaves when the target is, and that the localizing class of module sheafification is monoidal; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/MonoidalClosed.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 67 declarations of the source file 56 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `PresheafOfModules.tmulRight` is `PresheafOfModules.stacksTmulRight` here; `PresheafOfModules.tmulRight_apply` is `PresheafOfModules.stacks_tmulRight_apply` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
