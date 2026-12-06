# Tensor products of stalks and germs

Module `StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For 𝒪_X-modules L, N, `Scheme.Modules.stacksTensorObj` is their sheaf tensor product. `tensorStalkEquiv` gives the 𝒪_{X,x}-linear equivalence of Stacks Tag 01CB

(L ⊗_{𝒪_X} N)_x ≅ L_x ⊗_{𝒪_{X,x}} N_x.

`tensorStalkEquiv_germ` sends the germ of a pure tensor from sections m, n over a common neighbourhood of x to m_x ⊗ n_x. These are the specialization of the sheaf tensor-stalk comparison and its pure-tensor formula to the structure sheaf of X; the formula uses the germ after the section tensor has mapped into the sheaf tensor product. The product of stalk elements, its compatibility with specialization, the generator and basis statements and the two lemmas of linear algebra that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/TensorStalkGenerators.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 3 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.germ_res_eq_and_stalkSpecializes_eq`, `AlgebraicGeometry.isStalkBasis_tensorStalkTmul`, `AlgebraicGeometry.span_singleton_tensorStalkTmul_eq_top`, `AlgebraicGeometry.tensorStalkEquiv_tensorStalkTmul`, `AlgebraicGeometry.tensorStalkTmul`, `AlgebraicGeometry.tensorStalkTmul_germ`, `AlgebraicGeometry.tensorStalkTmul_smul_smul`, `AlgebraicGeometry.tensorStalkTmul_stalkSpecializes`, `Submodule.span_singleton_tmul_eq_top`, `TensorProduct.bijective_smul_tmul`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.tensorObj` is `AlgebraicGeometry.Scheme.Modules.stacksTensorObj` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
