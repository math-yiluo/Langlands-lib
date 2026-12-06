# Stalks of a tensor product of sheaves of modules on a ringed space

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorStalkRingedSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space `X`, sheaves of `O_X`-modules `F`, `G` and a point `x`, the file constructs an isomorphism `(F ⊗ G)_x ≅ F_x ⊗[O_x] G_x`, linear over the stalk ring `O_x`, sending the germ of `m ⊗ n` to `germ m ⊗ germ n`, and proves it natural in `F` and `G`. Here `F ⊗ G` is the library's sheaf tensor product `Stacks.SheafOfModules.Tensor.sheafTensor`, the sheafification of `U ↦ F(U) ⊗[O_X(U)] G(U)`.

## Main definitions

- `ringStalk X x`, `grpStalk X F x`: the stalk ring `O_x`, and the stalk of a presheaf of modules as an abelian group (Mathlib's stalk of the underlying presheaf).
- `stalkModule` (instance): Mathlib's `O_x`-module structure on `F_x`; `stalkModule_germ_smul`: `germ (r • m) = germ r • germ m`.
- `stalkMap`, `stalkMapL`: the map `F_x → F'_x` induced by `φ : F ⟶ F'`, and the same as an `O_x`-linear map.
- `toTensorSheafSection`: the map `F(U) ⊗ G(U) → (F ⊗ G)(U)` given by the sheafification unit.
- `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso X x F G`: the isomorphism, chosen by `Classical.choice` from `exists_tensorStalkIso`.

## Main results

- `exists_tensorSheafStalkIso`: the stalk of `F ⊗ G` is `O_x`-linearly isomorphic to the stalk of the presheaf tensor product, compatibly with germs: sheafification does not change stalks (the comment cites Tag 007X).
- `exists_presheafTensorStalkIso`: the stalk of the presheaf `U ↦ F(U) ⊗ G(U)` is `O_x`-linearly isomorphic to `F_x ⊗ G_x`, with `germ (m ⊗ n) ↦ germ m ⊗ germ n`.
- `exists_tensorStalkIso` and `tensorStalkIso_germ`: the composite isomorphism, and its value on germs of pure tensors.
- `tensorStalkIso_natural`: for `φ : F ⟶ F'` and `ψ : G ⟶ G'`, `(φ_x ⊗ ψ_x) ∘ tensorStalkIso = tensorStalkIso ∘ (φ ⊗ ψ)_x` as `O_x`-linear maps.

## Proof

At the presheaf stage both directions are built by hand from universal properties of colimits: `phiHom` sends the germ of `m ⊗ n` to `germ m ⊗ germ n`, and `psiHom` comes from a biadditive map shown balanced over `O_x` by restricting representatives to a common neighbourhood. The sheaf stage uses that the stalk map of the sheafification unit is bijective; naturality is checked on germs of pure tensors.

## Watch for

- `tensorStalkIso` is defined by choice from an existence statement; it is characterised on germs of pure tensors by `tensorStalkIso_germ`.
- The ringed space is `X : RingedSpace.{u, u}`, and the modules live in the same universe `u`.

## References

Tag 01CB, attributed to `tensorStalkIso`, `tensorStalkIso_germ` and `tensorStalkIso_natural`; the comments also cite Tags 01CA and 007X.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CB](https://stacks.math.columbia.edu/tag/01CB) | `tensorStalkIso` |  |
| [01CB](https://stacks.math.columbia.edu/tag/01CB) | `tensorStalkIso_germ` | canonical: the isomorphism sends the germ of m ⊗ n to germ m ⊗ germ n |
| [01CB](https://stacks.math.columbia.edu/tag/01CB) | `tensorStalkIso_natural` | functorial in F and G: (φ ⊗ ψ)_x corresponds to φ_x ⊗ ψ_x for all φ : F ⟶ F', ψ : G ⟶ G' |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 3.1.6 | `stalkMap` | special case |
| SGA | 4 IV 13.5 | `tensorStalkIso` | ringed spaces |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorStalkRingedSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 48 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheafMap_comp`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
