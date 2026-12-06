# Sheaf Hom out of a direct image along a closed quotient morphism

Module `StacksFrontier.Topology.Sheaves.Functors.Module.ExactSupportInternalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be a `ClosedQuotientMorphismOfRingedSpaces`, that is i : Z → X a homeomorphism onto a closed subset whose comorphism 𝒪_X → i_*𝒪_Z is surjective, with spaces, rings and modules in one universe. Write ℰom(𝒪_Z, −) for `sheafHomExactSupport`, the right adjoint of i_* (Tag 0A75), and SheafHom(M, −) for the internal Hom `internalHomSecondFunctor`. `siteX` and `siteZ` are the open-cover topologies on the opens of X and Z.

## Main result

`sheafHomPushforwardNatIso N`: for a sheaf of 𝒪_Z-modules N, an isomorphism of functors of the 𝒪_X-module F

SheafHom_{𝒪_X}(i_*N, F) ≅ i_* SheafHom_{𝒪_Z}(N, ℰom(𝒪_Z, F)),

the underived form of Tag 0E2I. Both sides are right adjoints in F:

- `tensorPushforwardAdjunction N`: (i_*N) ⊗_{𝒪_X} − is left adjoint to SheafHom_{𝒪_X}(i_*N, −), the tensor–Hom adjunction of Tag 03EO.
- `tensorPushforwardExactSupportAdjunction N`: i_*(N ⊗_{𝒪_Z} −) is left adjoint to SheafHom_{𝒪_Z}(N, ℰom(𝒪_Z, −)), composing the tensor–Hom adjunction on Z with i_* ⊣ ℰom(𝒪_Z, −).
- `pushforwardTensorPullbackAdjunction N` composes this further with i^* ⊣ i_* (Tag 0096): C ↦ i_*(N ⊗_{𝒪_Z} i^*C) is left adjoint to the right-hand side.

`projectionFormulaLeftAdjointIso N` identifies the two left adjoints, (i_*N) ⊗ C ≅ i_*(N ⊗ i^*C), by the library's projection formula for a closed quotient morphism. Uniqueness of right adjoints then gives the isomorphism, and `sheafHomPushforwardNatIso_hom` says that its forward map is the conjugate (mate) of the inverse of `projectionFormulaLeftAdjointIso N`. This rests on `CategoryTheory.rightAdjointUniq_ofNatIsoLeft_hom`: for adjunctions L₁ ⊣ R₁ and L₂ ⊣ R₂ and e : L₁ ≅ L₂, transporting the second adjunction along e and comparing right adjoints gives the conjugate of e⁻¹.

## Naturality in N

For ν : N → N′, `sheafHomPushforwardMap ν` and `pushforwardSheafHomExactSupportMap ν` are the maps from the functors at N′ to those at N on the two sides, defined as the conjugates of the maps that ν induces on the left adjoints. `projectionFormulaLeftAdjointIso_natural` is the naturality of the projection formula in N, and `sheafHomPushforwardNatIso_natural` says that the isomorphisms at N and N′ commute with these maps; the proof uses that conjugation respects composition.

## Auxiliary lemmas

`Stacks.AffineProjectionFormula.sheafTensor_obj_map_eq` and `sheafTensor_map_app_eq` say that the curried tensor product with one argument fixed acts on a morphism as the uncurried one acts on that morphism paired with an identity. `projectionFormulaMap_natural_second` and `projectionFormulaMap_natural_first` restate the naturality of the map f_*G ⊗ H → f_*(G ⊗ f^*H) in H and in G in that form, for any morphism f : Z → X of ringed spaces.

## Watch for

The maps in N are defined as conjugates; the file does not compare them with the functoriality of Hom in its first variable. No quasi-coherence is assumed. The module docstring also cites Tag 0FZE.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Functors/Module/ExactSupportInternalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 17 are kept. The 1 left out are not needed by the results for which the extract is made: `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.projectionFormulaLeftAdjointIso_hom_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
