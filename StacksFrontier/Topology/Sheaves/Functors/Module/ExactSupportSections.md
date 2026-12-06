# Closed quotient morphisms of ringed spaces and descent of modules

Module `StacksFrontier.Topology.Sheaves.Functors.Module.ExactSupportSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A `ClosedQuotientMorphismOfRingedSpaces` (in the namespace `RingedSpaceModuleAdjunction`) bundles ringed spaces X and Z in one universe u and a morphism i : Z → X whose underlying map is a closed embedding (`isClosedEmbedding`) and whose comorphism 𝒪_X → i_*𝒪_Z is locally surjective (`isLocallySurjective`). Modules are taken in the universe max u v, for any v.

## Main definitions and results

- `kernelIdeal U` is the kernel of 𝒪_X(U) → 𝒪_Z(i⁻¹U); `map_mem_kernelIdeal` says that restriction maps preserve these ideals.
- `opensFunctor` sends an open V of Z to X ∖ i(Z ∖ V), the largest open of X with inverse image V, and `opensAdjunction` makes it right adjoint to U ↦ i⁻¹U. Lemmas describe it: `opensMap_opensFunctor_obj` (its inverse image is V), `le_opensFunctor_obj_iff`, `opensFunctor_obj_inf`, `opensFunctor_obj_iSup_le`, and `opensComplRange`, the open complement of i(Z).
- `pushedRingSheaf` is i_*𝒪_Z as a sheaf of rings on X. It is the zero ring on every open disjoint from i(Z), so an i_*𝒪_Z-module vanishes there (`eq_zero_of_opensMap_eq_bot`).
- `isSheaf_opensFunctor_op_comp`: precomposing with `opensFunctor` takes a sheaf of abelian groups on X that vanishes on the opens disjoint from i(Z) to a sheaf on Z.
- `modulePushforwardPushedRing` is pushforward from 𝒪_Z-modules on Z to i_*𝒪_Z-modules on X, and `moduleDescend` goes back, with `moduleDescend M` (V) = M(X ∖ i(Z ∖ V)). `moduleDescendAdjunction` makes descent right adjoint to pushforward; it is first built on presheaves of modules (`descendPresheafAdjunction`) and then restricted to sheaves.
- `moduleDescendCompPushforwardIso`: descent followed by pushforward is isomorphic to the identity of i_*𝒪_Z-modules. The key step, `bijective_descendCounitPresheaf_app`, says that a sheaf of i_*𝒪_Z-modules has the same sections over U as over the largest open with the same inverse image, since the two differ by an open off i(Z).

## Watch for

The adjunction is over i_*𝒪_Z, not over 𝒪_X. The descent functor is built by hand because `opensFunctor` is not a continuous functor of sites. The field `isLocallySurjective` is not used by any result of the file, and `moduleDescendCompPushforwardIso` is not the equivalence of Tag 08KS: identifying i_*𝒪_Z-modules with 𝒪_X-modules killed by the kernel ideal is not done. The module docstring also lists a statement that pushforward along i is pushforward over i_*𝒪_Z followed by restriction of scalars; the file does not hold it.

The file cites Tag 0A74 and the situation of Tag 08KS.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Functors/Module/ExactSupportSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 60 declarations of the source file 52 are kept. The 8 left out are not needed by the results for which the extract is made: `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.descendCounitPresheaf_app_apply`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.descendHomEquivInvFun_app_apply`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.descendPresheaf_obj_presheaf`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.eq_zero_of_le_opensComplRange`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.mem_kernelIdeal_iff`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.modulePushforwardPushedRing_eq`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.modulePushforward_eq`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.pushedRingHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
