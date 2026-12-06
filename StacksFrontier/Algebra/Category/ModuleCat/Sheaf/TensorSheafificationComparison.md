# Sheafification and the tensor product of presheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒪` be a presheaf of commutative rings on a site `(C, J)` whose underlying presheaf of rings is a sheaf. For presheaves of `𝒪`-modules `F'`, `G'` with sheafifications `F'^#`, `G'^#`, the sheafification units induce a morphism `(F' ⊗ G')^# ⟶ (F'^# ⊗ G'^#)^#`, where `⊗` is the objectwise tensor product; the file proves that it is an isomorphism. It also sets up the objects on which the library's tensor product of sheaves of modules is built.

## Main definitions

- `Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf 𝒪` and `structureSheaf 𝒪 h𝒪`: the underlying presheaf of rings, and the same packaged as a sheaf of rings.
- `sheafify`, `sheafifyAdjunction`, `toSheafify P : P ⟶ P^#`: sheafification of presheaves of modules, its adjunction and its unit.
- `tensorUnitMap` and `tensorSheafifyComparison`: the map `F' ⊗ G' ⟶ F'^# ⊗ G'^#` and its sheafification.
- `tensorSheafifyIso`: the isomorphism `(F' ⊗ G')^# ≅ (F'^# ⊗ G'^#)^#`.
- `Stacks.SheafOfModules.monoidalCategoryPresheafOfModules`, `symmetricCategoryPresheafOfModules`: Mathlib's symmetric monoidal structure on presheaves of modules, re-indexed by `structureSheaf 𝒪 h𝒪`; declared as local instances, which other files switch on locally.

## Main results

- `isIso_sheafify_map_toSheafify`: sheafification inverts every unit `P ⟶ P^#`.
- `W_whiskerRight`: if the underlying map of abelian presheaves of `f` lies in `J.W` (is locally bijective), so does that of `f ▷ X`. Its halves are `W_whiskerRight_isLocallySurjective`, which needs only local surjectivity of `f`, and `W_whiskerRight_isLocallyInjective_of_W`.
- `isIso_sheafify_map_whiskerRight`, `isIso_sheafify_map_whiskerLeft`: if sheafification inverts `f`, it inverts `f ⊗ 𝟙 X` and `𝟙 X ⊗ f`.
- `tensor_sheafify_isIso`: `tensorSheafifyComparison` is an isomorphism.
- Helpers: `rTensor_ker_decomp` (for a surjective linear `g : M → N`, an element of `M ⊗ Q` killed by `g ⊗ 1` is a finite sum of `k ⊗ y` with `g k = 0`), a semilinear variant, and covering-sieve lemmas such as `iInf_finset_covering`.

## Proof

`W_whiskerRight` is proved by hand: local surjectivity on pure tensors; local injectivity by capturing a relation in a finitely generated submodule, lifting its generators on a covering sieve, and using right exactness of the tensor product of modules. The isomorphism statements (`tensor_sheafify_isIso` and the whiskering lemmas) are deduced instead from results imported from the library's general comparison of sheafification with tensor products (`PresheafOfModules.isIso_sheafification_tensor_units`, `PresheafOfModules.sheafificationTensorIso`).

## Watch for

- `𝒪` is a presheaf of commutative rings together with a sheaf condition `h𝒪` on its underlying presheaf of rings, not a Mathlib `Sheaf J CommRingCat`.
- The ring presheaf and the modules share one universe `w`. The file assumes `J.WEqualsLocallyBijective AddCommGrpCat` and `HasWeakSheafify J AddCommGrpCat`; the variable `J.HasSheafCompose (forget₂ CommRingCat RingCat)` is dropped from most theorems.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05NA](https://stacks.math.columbia.edu/tag/05NA) | `tensorSheafifyIso` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 II 1.1.1 | `iInf_finset_covering` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafificationComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
