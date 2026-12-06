# Extension by zero for sheaves of modules

Module `StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, 𝒪 a sheaf of rings on X (valued in `RingCat`, so possibly noncommutative), U an open subset with inclusion j, and `Usp U` the subspace U. Everything lives in one universe u. In the namespace `ExtensionByZeroModules`, `resRing U O` is 𝒪|_U, the pushforward of 𝒪 along the image functor on opens (continuous by the instance `imF_isContinuous`).

## Main definitions and results

- `jStar` is restriction j^* : Mod(𝒪) ⥤ Mod(𝒪|_U), with (j^*M)(W) = M(j(W)). `jShriek` is extension by zero j_!, defined as Mathlib's `SheafOfModules.pullback`, the left adjoint that exists by `sheafPushforwardIsRightAdjoint`; `jShriekAdjunction` is j_! ⊣ j^*.
- `toPushRing` is 𝒪 ⟶ j_*(𝒪|_U), `jPush` is j_* : Mod(𝒪|_U) ⥤ Mod(𝒪), `jStarAdjunction` is j^* ⊣ j_*, and `openImmersionTriple` is the adjoint triple j_! ⊣ j^* ⊣ j_*.
- `jStarPushIso` gives j_* ⋙ j^* ≅ 𝟭, since j⁻¹(j(W)) = W for an open W of U; so the counit of j^* ⊣ j_* is invertible (`isIso_jStarAdjunction_counit`), hence the unit of j_! ⊣ j^* is invertible (`isIso_jShriekAdjunction_unit`) and j_! is fully faithful (`jShriekFullyFaithful`).
- `jpStar`, restriction j_p of presheaves of modules, has the left adjoint `jpShriek`, the presheaf extension by zero j_{p!}. `isZero_jpShriek_obj`: (j_{p!}M)(V) = 0 for every open V ⊄ U. Hence `isZero_stalk_jpShriek` and `isZero_stalk_jShriek`: for x ∉ U the stalk of j_{p!}M, and of j_!F, at x is zero.
- `isIso_of_stalk_isIso`: a morphism of sheaves of 𝒪-modules that is an isomorphism on all stalks is an isomorphism.
- `counit_isIso_of_stalk_isZero`: if G_x = 0 for every x ∉ U, the counit j_!(j^*G) ⟶ G is an isomorphism.

The vanishing of j_{p!}M off U is proved by writing M as the cokernel of a map between coproducts of free presheaves of modules on representables, which j_{p!} preserves as a left adjoint; `jpShriekFreeYonedaIso` sends the free presheaf on `yoneda W` to the free presheaf on `yoneda (j W)`, which has no sections over V ⊄ U. `jShriekPresheafIso` identifies the abelian sheaf underlying j_!F with the sheafification of that of j_{p!}F, and sheafification does not change stalks. The counit is checked on stalks: at points of U by the triangle identity and the stalks of a restriction, outside U because both stalks vanish.

## Watch for

Stalks are those of the underlying presheaves of abelian groups. The module docstring cites Tag 00AB and announces one declaration stating full faithfulness and that the essential image of j_! consists of the G with G_x = 0 off U; the file does not contain it, and states the essential image only through `isZero_stalk_jShriek` and `counit_isIso_of_stalk_isZero`. `sheafPushforwardIsRightAdjoint` is a special case of SGA 4 IV 11.3.1.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 11.3.1 | `sheafPushforwardIsRightAdjoint` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/OpenImmersion/ModuleExtensionByZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 40 are kept. The 4 left out are not needed by the results for which the extract is made: `ExtensionByZeroModules.full_and_faithful_and_essImage_jShriek`, `ExtensionByZeroModules.imF_comp_isContinuous`, `ExtensionByZeroModules.jShriek_essImage`, `ExtensionByZeroModules.jpShriek_preservesColimitsOfSizeZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
