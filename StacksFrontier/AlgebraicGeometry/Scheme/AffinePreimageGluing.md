# Gluing morphisms over affine preimages

Module `StacksFrontier.AlgebraicGeometry.Scheme.AffinePreimageGluing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : T ⟶ S` and any open `U ⊆ S`, `preimageIsoPullback` identifies `f⁻¹U` with `T ×_S U` by the pullback property of the restriction square. `preimageIsoPullback_hom_fst` identifies the projection to T with the inclusion, and `map_comp_preimageIsoPullback_inv` compares the maps for nested opens by cancelling that inclusion.

Given morphisms to Y on the fibre products over all affine `U ⊆ S`, compatible under inclusions of affine opens, `glueOverAffinePullbacks` glues them to `T ⟶ Y` using the locally directed pulled-back affine basis cover. `fst_comp_glueOverAffinePullbacks` computes the restriction and `hom_ext_of_affinePullbacks` gives uniqueness. Transporting along the preimage isomorphisms gives `glueOverAffinePreimages`, `ι_glueOverAffinePreimages` and `hom_ext_of_affinePreimages`. The preimages need not themselves be affine.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/AffinePreimageGluing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
