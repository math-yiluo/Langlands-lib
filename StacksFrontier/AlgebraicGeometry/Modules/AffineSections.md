# Affine sections of maps and cokernels

Module `StacksFrontier.AlgebraicGeometry.Modules.AffineSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine scheme T, `specΓSectionsEquiv` identifies global sections of a module with the module assigned to its pushforward along T ≅ Spec Γ(T,⊤), naturally in the module. Pushforward along an isomorphism is an equivalence (`pushforwardEquivOfIso`) and agrees with pullback along the inverse (`pullbackIsoPushforward`, by uniqueness of left adjoints); hence pullback along an isomorphism reflects isomorphisms (`Scheme.Modules.stacks_isIso_of_isIso_pullback_map`). The quasi-coherence and tilde comparison lemmas apply the affine equivalence to maps in this form.

For quasi-coherent modules on an affine scheme, `surjective_sectionsLinearMap_of_epi` takes an epimorphism to a surjective map on global sections; on a spectrum this is `epi_moduleSpecΓFunctor_map`, proved from the invertibility of the counit of the tilde–sections adjunction and faithfulness of `tilde.functor`. The isomorphisms `cokernelSpecΓIso` and `sectionsCokernelEquiv` identify sections of the sheaf cokernel with the module cokernel, first on a spectrum and then on any affine scheme. Also, `bijective_baseChange_sectionsLinearMap_of_isIso_pullback` transfers an isomorphism after pullback to a residue field to bijectivity of the base change of the map of global sections. Here `M`, `N` are quasi-coherent, the hypothesis is invertibility of the pullback of `φ` along `T.fromSpecResidueField t`, and the base change is to the residue field of a prime `p` of `Γ(T, ⊤)` with `(T.isoSpec.hom t).asIdeal = p`. The proof factors `T.fromSpecResidueField t` through `Spec κ(p)` (`fromSpecResidueField_eq_comp`), moves the hypothesis to the direct image along `T.isoSpec.hom`, uses naturality of the counit of the tilde–sections adjunction to reach the pullback of the tilde of the map of sections, and transports the resulting bijectivity along `specΓSectionsEquiv` (`LinearMap.bijective_baseChange_comp`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/AffineSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_pullback_map` is `AlgebraicGeometry.Scheme.Modules.stacks_isIso_of_isIso_pullback_map` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
