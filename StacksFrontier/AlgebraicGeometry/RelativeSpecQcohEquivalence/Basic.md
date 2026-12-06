# Quasi-coherent modules on a relative spectrum

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecQcohEquivalence.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent algebra A on a scheme S and π : Spec_S A ⟶ S, `pushforwardRingIso` identifies π_* 𝒪 with A as sheaves of rings, and `structureMap_comp_pushforwardRingIso` says it is compatible with the structure maps from 𝒪_S.

Let `e : R ≅ R'` be an isomorphism of sheaves of rings with `α ≫ e.hom = α'` for structure maps α, α' from 𝒪_S, and assume R and R' are quasi-coherent as 𝒪_S-modules. Then an R'-module M is quasi-coherent if and only if its restriction of scalars along `e.hom` is (`isQuasicoherent_restrictScalars_hom_iff`), and likewise along `e.inv` (`isQuasicoherent_restrictScalars_inv_iff`); the first is proved by comparing both sides with quasi-coherence of the underlying 𝒪_S-modules, the second is the first for `e.symm`. `isQuasicoherent_inverseImage_restrictScalars_inv` restates the second as an equality of object properties, and `qcohRestrictScalarsEquivalence` restricts the scalar equivalence to the quasi-coherent subcategories, and `qcohPushforwardRingEquivalence` is its case `e = pushforwardRingIso A`.

`relativeSpecQcohEquivalence` composes the equivalence given by direct image along π for quasi-coherent modules (π being affine) with this change of scalars, giving an equivalence between quasi-coherent modules on the relative spectrum and quasi-coherent A-modules on S. The latter keep their A-action; this is not an equivalence with all quasi-coherent 𝒪_S-modules.

The module docstring also announces a formula for the functor of the equivalence and the existence and uniqueness of a quasi-coherent module on Spec_S A with given direct image; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecQcohEquivalence/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.exists_iso_relativeSpecQcohPushforward`, `Stacks.AffineAlgebraEquivalence.isoOfRelativeSpecQcohPushforwardIso`, `Stacks.AffineAlgebraEquivalence.relativeSpecQcohEquivalence_functor_obj_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
