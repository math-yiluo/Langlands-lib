# Determinant lines of products

Module `StacksFrontier.Algebra.Module.Projective.Determinant.ShortExact.ProdDeterminant`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For finite projective modules `A`, `B` over a commutative ring `R`, `determinantSubmodule_prodEquiv` constructs an equivalence `det A ⊗[R] det B ≃ det (A × B)` sending `a ⊗ b` to `(⋀inl)(a) * (⋀inr)(b)`. Each determinant means the submodule of the exterior algebra annihilated by left multiplication by all degree-one vectors. The equivalence and its value formula are private; the file has no public declaration.

The graded tensor-product description of the exterior algebra of `A × B` turns these annihilator conditions into two kernel conditions, one for each factor. A finite spanning family in each module suffices; the exterior grading involution allows the second family to be tested by right multiplication. The intersection of the kernels is the image of the tensor of the two annihilators (`tensorKerInf`), using flatness from projectivity; projectivity of the annihilator line comes from its identification with the invertible determinant line. The module docstring lists a public form of this lemma as its main result; that public form is not in the file. Transporting that tensor to the intersection gives the formula on pure tensors. The other private constructions include `determinantSubmodule_mapEquiv`, which transports the annihilator line along a linear equivalence, and `exactEquivProd`, which identifies the middle term of a short exact sequence with the product of the ends when the quotient is projective, by choosing a section.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Projective/Determinant/ShortExact/ProdDeterminant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 29 are kept. The 1 left out are not needed by the results for which the extract is made: `ProjectiveDeterminant.range_mapIncl_ker_eq_ker_rTensor_inf_ker_lTensor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
