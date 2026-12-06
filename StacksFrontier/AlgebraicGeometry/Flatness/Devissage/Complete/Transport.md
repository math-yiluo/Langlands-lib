# Transport of complete dévissages under source and module isomorphisms

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Transport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` and `f' : X' ⟶ S` be locally of finite type and let `F` and `F'` be quasi-coherent modules of finite type on their respective sources. Given an isomorphism `e : X' ≅ X` over `S` and an isomorphism from the inverse image of `F` along `e.hom` to `F'`, `AlgebraicGeometry.OneStepDevissage.ofSourceIso` transports a one-step dévissage. It replaces the closed immersion `i : Z ⟶ X` by `e⁻¹ ∘ i`, keeps the closed and smooth schemes and their intermediate module, and uses affine base change for the identification with the direct image. The pointed version `OneStepDevissageAt.ofSourceIso` also requires the chosen point of `X'` to map to the chosen point of `X`.

`fiberIsoOfSourceIso` is the induced isomorphism of fibres over any point of `S`, obtained by the map of pullbacks along the spectrum of the residue field. Pullback of finite-type supports and the compatible module isomorphism give `fiberSupportHomeoOfSourceIso`, preserving support membership and both global and local Krull dimensions. In a cartesian square with a changed base, `fiberMapOfIsPullback` instead constructs the fibre map, which is surjective by base change of a morphism of spectra of residue fields. It sends generic point to generic point for geometrically irreducible fibres (`fiberMapOfIsPullback_genericPoint`).

With the source fixed and a module isomorphism `F' ≅ F`, `OneStepDevissage.ofModuleIso` replaces the identification with the direct image by its composite with that isomorphism. `OneStepDevissageAt.ofClosedModuleIso` permits replacing the intermediate module on `Z` by an isomorphic quasi-coherent module of finite type. Support identities are transported by the pulled-back module isomorphisms.

Auxiliary results: `Scheme.Modules.stacksPullbackFreeIso` identifies the inverse image of a free module with the free module on the same index type; `isIso_pullback_map_fromSpecResidueField` says that a morphism of modules invertible over the residue field of `j y'` has inverse image along `j` invertible over the residue field of `y'`; `IsGenericPoint.map_eq_of_surjective` and `IsGenericPoint.map_eq_of_isOpenEmbedding` send generic points to generic points; and support, finite type and quasi-coherence are invariant under isomorphism of modules (`SheafOfModules.mem_supp_iff_of_iso`, `SheafOfModules.isFiniteType_of_iso`, `SheafOfModules.isQuasicoherent_of_iso`).

The two transports extend to stages, chains and pointed or nonempty versions, including `CompleteDevissageAt.ofSourceIso` and `CompleteDevissageAt.ofModuleIso`. A chain’s first stage is transported; its later stages are reused because they depend on the unchanged cokernel on the smooth scheme. The empty case uses preservation of zero modules. These are transports of existing dévissages, not existence results. Transport along an isomorphism of the base with its fibre, dimension and residue-field comparisons, the direct image along an inverse isomorphism as an inverse image, and the invariance of the cokernel of a stage and of support dimensions of inverse images are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/Transport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 114 declarations of the source file 62 are kept. The 52 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.pullbackFreeIso` is `AlgebraicGeometry.Scheme.Modules.stacksPullbackFreeIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
