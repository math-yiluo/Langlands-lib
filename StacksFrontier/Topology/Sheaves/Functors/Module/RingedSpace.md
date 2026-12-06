# The pullback–pushforward adjunction for module sheaves

Module `StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A morphism f : X ⟶ Y of ringed spaces gives an adjoint pair f^* ⊣ f_* between sheaves of 𝒪_Y-modules and sheaves of 𝒪_X-modules. Pushforward is (f_*F)(V) = F(f⁻¹V), with the 𝒪_Y-module structure restricted along f^♯ : 𝒪_Y ⟶ f_*𝒪_X.

## Construction

`structureSheafRing` views the commutative structure sheaf as a sheaf of rings on the opens, and `ModuleSheaves X` is Mathlib's category `SheafOfModules` over it. In `RingedSpaceModuleAdjunction`, `structureSheafHom` is the map f^♯, using the continuous functor `opensMap` of inverse images of opens (`opensMap_isContinuous`).

- `modulePushforward` is the module pushforward along f^♯, and `modulePushforward_additive` makes it additive. The instance `pushforward_structureSheafHom_isRightAdjoint` obtains a left adjoint from the presheaf construction and Mathlib's site-level result; `modulePushforward_isRightAdjoint` restates it for `modulePushforward`.
- `modulePullback` is Mathlib's chosen left adjoint, so f^* is not defined as f⁻¹G ⊗_{f⁻¹𝒪_Y} 𝒪_X; `modulePullbackPushforwardAdjunction` is the adjunction, and `modulePullback_additive` follows from it, a left adjoint being additive.
- `modulePullbackObjUnitIso` is an isomorphism f^*𝒪_Y ≅ 𝒪_X, namely the transpose of f^♯ under the adjunction, and `modulePullbackObjFreeIso` is an isomorphism f^*(𝒪_Y^{(I)}) ≅ 𝒪_X^{(I)} for every index type I. Both come from Mathlib's results for pullback along a functor of sites, which apply because `opensMap f` is final, being representably flat.

The lemma `coversTop_preimage` takes an open cover of Y indexed by I to the cover of X by the preimages, indexed by `ULift I`.

## Watch for

The spaces, rings, modules and the index type I all live in one universe. The bijection Hom(f^*G, F) ≃ Hom(G, f_*F) that the module docstring lists as a separate definition is not in the file; it is the hom-set bijection of `modulePullbackPushforwardAdjunction`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0095](https://stacks.math.columbia.edu/tag/0095) | `modulePushforward` | (1) |
| [0096](https://stacks.math.columbia.edu/tag/0096) | `modulePushforward` |  |
| [0096](https://stacks.math.columbia.edu/tag/0096) | `modulePullback` |  |
| [0096](https://stacks.math.columbia.edu/tag/0096) | `modulePullbackPushforwardAdjunction` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 III 1.9.1 | `opensMap` | special case |
| SGA | 4 III 1.9.1 | `opensMap_isContinuous` | continuity of f^{-1} |
| SGA | 4 IV 4.1.1 | `opensMap_isContinuous` | partial |
| EGA | 0 4.2.1 | `modulePushforward` | Ψ_* functor |
| SGA | 4 Vbis 1.3.6 | `modulePushforward` | ringed spaces, φ_* |
| EGA | 0 12.2.1 | `modulePushforward` |  |
| SGA | 3 VIIA 1.1 | `modulePushforward` | more general |
| SGA | 4 IV 13.2.1 | `modulePushforward` | special case |
| SGA | 4 V 5.0 | `modulePushforward` | special case |
| EGA | 0 4.4.3 | `pushforward_structureSheafHom_isRightAdjoint` | partial |
| SGA | 4 Vbis 1.3.6 | `pushforward_structureSheafHom_isRightAdjoint` | partial |
| SGA | 6 VI 2.3.1 | `pushforward_structureSheafHom_isRightAdjoint` | partial |
| EGA | 0 4.2.1 | `modulePushforward_isRightAdjoint` | more general |
| SGA | 4 Vbis 1.3.6 | `modulePushforward_isRightAdjoint` | partial |
| SGA | 6 VI 2.3.1 | `modulePushforward_isRightAdjoint` | partial |
| SGA | 4 IV 13.2.2 | `modulePullback` | ringed space, comm O |
| SGA | 4 IV 13.2 | `modulePullback` | u^* for ringed spaces |
| SGA | 4 Vbis 1.3.6 | `modulePullback` | ringed spaces, φ^* |
| SGA | 4 XVII 4.1 | `modulePullback` | ringed spaces |
| EGA | 0 4.3.1 | `modulePullback` |  |
| SGA | 3 III 0.1.4 | `modulePullback` | more general |
| SGA | 6 IV 2.6 | `modulePullback` | special case |
| SGA | 6 VI 2.3.1 | `modulePullback` | more general |
| SGA | 4 IV 13.4 | `modulePullbackPushforwardAdjunction` | a), ringed spaces |
| SGA | 4 Vbis 1.3.6 | `modulePullbackPushforwardAdjunction` | ringed spaces |
| EGA | 0 4.4.3 | `modulePullbackPushforwardAdjunction` | partial |
| EGA | III 7.7.9 | `modulePullbackPushforwardAdjunction` | more general |
| SGA | 3 I 4.6.4 | `modulePullbackPushforwardAdjunction` | more general |
| SGA | 4 IV 14.2 | `modulePullbackPushforwardAdjunction` | special case |
| SGA | 6 VI 2.3.1 | `modulePullbackPushforwardAdjunction` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Functors/Module/RingedSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 15 are kept. The 3 left out are not needed by the results for which the extract is made: `RingedSpaceModuleAdjunction.homEquiv`, `RingedSpaceModuleAdjunction.moduleSheaves_eq`, `RingedSpaceModuleAdjunction.moduleSheaves_instCategory_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 30 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 7 others belong to declarations left out.
