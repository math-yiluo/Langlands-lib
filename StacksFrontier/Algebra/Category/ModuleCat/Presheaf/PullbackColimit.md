# A sectionwise colimit model for pullback of presheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : C ⥤ D` be a functor of small categories in universe `u`, and let `R` be a presheaf of commutative rings on `D` in universe `w`, with `UnivLE.{u,w}`. For a presheaf `A` of modules over `F.op ⋙ R`, write `L₀ A` for the construction `Stacks.PullbackColimit.obj F R A`. Over `U` it is the colimit in `R(U)`-modules of
`(V, h : U → F V) ↦ R(U) ⊗_{R(F V)} A(V)`.
The index category is `CostructuredArrow F.op (op U)`; transition maps extend scalars on the restriction maps of `A`. The map associated to `U' → U` reindexes the colimit and restricts the `R(U)`-coefficient of each pure tensor (`restrictionMap_germ`).

`Stacks.PullbackColimit.colimitPullbackAdjunction` makes `colimitPullback F R` left adjoint to restriction along `F` with coefficients `R`. The hom-set bijection sends a map `L₀ A → M` to evaluation on germs `1 ⊗ a` at the identity indices; the inverse descends the maps on diagram terms induced by the given maps on `A(V)` and restriction in `M`. Colimit extensionality and the generators `1 ⊗ a` prove that the transposes are inverse.

For `α : S → F.op ⋙ R`, `Stacks.PullbackColimit.modelAdjunction` composes this adjunction with the one for extension of scalars along `α`. By uniqueness of left adjoints, `Stacks.PullbackColimit.pullbackIso` identifies Mathlib's pullback with that composite. The instance `Stacks.PullbackColimit.isRightAdjoint_pushforward` makes the pushforward along `α` a right adjoint with module sections in universe `w`.

The formula is for presheaves and uses a colimit over the indicated category. The index category need not be filtered, although some docstrings call the colimit filtered. The module docstring also announces filteredness for `F = Opens.map f` and a formula for the sections of the pullback; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/PullbackColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 58 declarations of the source file 46 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
