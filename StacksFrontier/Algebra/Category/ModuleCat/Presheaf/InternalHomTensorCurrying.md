# Currying on slices for presheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHomTensorCurrying`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a category `C`, and let `F,G,H` be presheaves of `O`-modules. The ring and module values are in universe `max u v w`, where `u` and `v` are the object and morphism universes of `C`. Given a morphism `a : (F ⊗ G)|_U ⟶ H|_U` over the slice `C/U`, `Stacks.PresheafOfModules.InternalHom.restrTensorHom` reads its component over `W ⟶ U` as a linear map on the ordinary tensor product of sections at `W`.

For `p : S ⟶ U` and `x ∈ F(S)`, `curryValueMap` assigns to each `q : T ⟶ S` the linear map `y ↦ a_{p∘q}(x|_T ⊗ y)` from `G(T)` to `H(T)`. Naturality of `a` gives compatibility with restriction in `T`, producing a morphism `G|_S ⟶ H|_S` by `currySectionValue`. Tensor bilinearity and semilinearity of restriction give `currySectionMap`, a linear map from `F(S)` into the internal Hom at `S`. The map `evalAtIdLinear` takes an internal-Hom section at `S` to its component at the identity of the slice, a linear map on sections over `S`.

The helpers `restrSection`, `sectionOfRestr` and `ofRestrHom` retype sections and linear maps of `M` over `W` as those of `M|_U` over `W ⟶ U` and back, and the remaining lemmas state naturality and restriction identities on sections. The module docstring announces the currying isomorphism `Hom_O(F ⊗_O G, H) ≅ Hom_O(F, Hom_O(G, H))` and its naturality; they are not in this file.

References: Stacks Project, Tags 03EM and 03EO.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/InternalHomTensorCurrying.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 60 declarations of the source file 21 are kept. The 39 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
