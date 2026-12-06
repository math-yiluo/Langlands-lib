# Tensor products of associated sheaves on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.AffineTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` and `R`-modules `M`, `N`, `tildeTensorIso R M N` is an isomorphism `(M ⊗[R] N)~ ≅ M~ ⊗ N~` of sheaves of modules on `Spec R`. The right side is `specTensorSheaf R (tilde M) (tilde N)`, the sheafification of the sectionwise tensor product `specTensorPresheaf`; `isSheaf_specStructureRingPresheaf` records that the structure presheaf of `Spec R` is a sheaf of rings, in the form this sheafification needs.

- `tildeTensorIso_hom_tmul`: read through the adjunction between `tilde` and global sections, the isomorphism sends `m ⊗ n` to the image under the sheafification unit of the tensor of the global sections of `M~` and `N~` given by `m` and `n`.
- `tildeTensorIso_natural`: for `f : M ⟶ M'` and `g : N ⟶ N'`, `tilde.map (f ⊗ g)` followed by the isomorphism for `M'`, `N'` equals the isomorphism for `M`, `N` followed by `tildeTensorSheafMap R f g`.

The comparison is built on the presheaf `U ↦ 𝒪(U) ⊗_R M`: over each open, base change identifies `𝒪(U) ⊗_R (M ⊗_R N)` with `(𝒪(U) ⊗_R M) ⊗_𝒪(U) (𝒪(U) ⊗_R N)`. This is sheafified and transported to `tilde` along the natural isomorphism with the associated sheaf (Tag 01I7). `tildeTensorIso` is chosen from an existence statement that also gives the pure-tensor equation. Naturality is checked on pure tensors after transposing across the adjunction.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01I8](https://stacks.math.columbia.edu/tag/01I8) | `tildeTensorIso` | tensor_product |
| [01I8](https://stacks.math.columbia.edu/tag/01I8) | `tildeTensorIso_hom_tmul` | tensor_product |
| [01I8](https://stacks.math.columbia.edu/tag/01I8) | `tildeTensorIso_natural` | tensor_product |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 12.7 | `specTensorSheaf` | special case |
| EGA | I 1.3.12 | `tildeTensorIso` | (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Schemes/ZariskiAndSeparation/AffineTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 18 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.structureSheaf_eq_ringSheaf`, `AlgebraicGeometry.tildeTensorIso_eq_of_hom_tmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
