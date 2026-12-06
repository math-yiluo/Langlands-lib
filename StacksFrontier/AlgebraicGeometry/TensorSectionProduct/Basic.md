# Nonvanishing of a tensor of sections

Module `StacksFrontier.AlgebraicGeometry.TensorSectionProduct.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If sections `e_F, e_G` generate the sections of `F, G` on every smaller open of W, `exists_smul_germ_tensorSection` shows that their tensor generates the tensor-product stalk at any `x ∈ W`. The presheaf tensor maps surjectively on stalks to the sheaf tensor product (`surjective_pstalkHom_toTensorSection`); represent a germ by a finite sum of pure tensors and write both factors using their generators.

For invertible `F, G` on a scheme and sections over any open, `germ_tensorSection_notMem_maximalSmul_iff` says that the tensor germ is outside the maximal-ideal submodule exactly when both factor germs are. Trivialize the factors locally and use that a product of the two coefficients in the local ring is a unit exactly when both are units. Hence `nonvanishingLocus_tensorSection` gives the intersection formula for global sections, and `mem_nonvanishingLocus_iff_of_resTop_eq` applies the same test when a global section is expressed locally as such a tensor.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.6.13.1 | `nonvanishingLocus_tensorSection` | (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorSectionProduct/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.TensorSectionProduct.pgerm_eq_germ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
