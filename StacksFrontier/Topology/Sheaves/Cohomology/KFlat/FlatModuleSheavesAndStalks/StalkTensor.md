# Tensor products and injectivity on stalks

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.FlatModuleSheavesAndStalks.StalkTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space, with one universe for the space, the rings and the modules, and let M, N be O_X-modules. Write P = M ⊗ N for their sectionwise (presheaf) tensor product.

## The stalk of the presheaf tensor product

`OXModule.presheafTensorStalkInv M N x` is the O_{X,x}-linear map Mₓ ⊗_{O_{X,x}} Nₓ → Pₓ sending germ_U(m) ⊗ germ_V(n) to the germ over U ∩ V of m|_{U∩V} ⊗ n|_{U∩V} (`presheafTensorStalkInv_tmul_germ`). It is inverse to the forward map `presheafTensorStalkFwd` of `Basic`: `presheafTensorStalk_fwd_inv` and `presheafTensorStalk_inv_fwd` prove both composites are the identity. The pairing is descended to the colimit of neighbourhoods one variable at a time (the helpers `ptsInv_*`); balancing and linearity are checked after passing to a common neighbourhood, and the two identities on germs of simple tensors.

## Stalk maps and monomorphisms

For f : M → N, `stalkMapAdd` is the map of stalks of underlying abelian sheaves and `stalkLinearMap` the same map as an O_{X,x}-linear map, with `stalkMapAdd_germ` on germs. `mono_of_stalkMapAdd_injective` and `stalkMapAdd_injective_of_mono` show that f is a monomorphism if and only if every stalk map is injective, through the corresponding criterion for sheaves of abelian groups (`mono_val_of_mono`, `inj_of_mono_val`).

## Tensoring and injectivity on stalks

`sheafifyStalkFwd_naturality` and `presheafTensorStalkFwd_naturality` make the stalk comparisons of sheafification and of the tensor product natural in the module; `tensorBy_map_app_tmul` computes f ⊗ F on simple tensors. With them:

- `tensorBy_stalk_injective_of_flat`: if every stalk map of f is injective and F is `FlatStalkwise`, the stalk map of (f ⊗ F) at every point is injective;
- `rTensor_stalkLinearMap_injective_of_tensorBy_stalk_injective`: if the stalk map of f ⊗ F at x is injective, so is fₓ ⊗ Fₓ.

Both conjugate by the bijective stalk maps of the sheafification unit and of the tensor comparison. They are the two stalk-local steps of Tag 05NE.

## Watch for

The forward and inverse maps are not bundled into an isomorphism, and the stalk of the sheaf tensor product is not identified with Mₓ ⊗ Nₓ in this file; the module docstring announces both isomorphisms (Tag 01CB) and an unfolding lemma for stalkwise Tor₁, none of which the file contains.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.4.3 | `stalkMapAdd` | partial |
| EGA | 0 4.4.3 | `stalkLinearMap` | special case |
| EGA | 0 6.7.2 | `tensorBy_stalk_injective_of_flat` | partial |
| EGA | IV 2.2.7 | `tensorBy_stalk_injective_of_flat` | partial |
| EGA | IV 2.2.9 | `tensorBy_stalk_injective_of_flat` | partial |
| EGA | IV 21.5.3 | `tensorBy_stalk_injective_of_flat` | partial |
| SGA | 3 VIB 11.7 | `tensorBy_stalk_injective_of_flat` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/FlatModuleSheavesAndStalks/StalkTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 38 are kept. The 4 left out are not needed by the results for which the extract is made: `OXModule.presheafTensorStalkFwd_germ`, `OXModule.presheafTensor_stalk_iso`, `OXModule.stalk_tensor_iso`, `OXModule.tor1IsZero_iff_stalk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 7 others belong to declarations left out.
