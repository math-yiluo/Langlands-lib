# Descent of elements along faithfully flat algebras

Module `StacksFrontier.RingTheory.Descent.FiniteTensorDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring and N an R-module. This file gives the element-level descent criterion for a faithfully flat algebra and for a finite family, including the form in which each double overlap is presented by its own algebra.

- `Module.Descent.exists_tmul_one_eq_of_cocycle` lifts x ∈ A ⊗ᵣ N to an element n ∈ N with 1 ⊗ n = x when A is faithfully flat over R and the two unit-insertion maps agree on x in A ⊗ᵣ (A ⊗ᵣ N).
- `Module.Descent.exists_forall_tmul_one_eq_of_cocycle` gives a common lift for a family xᵢ ∈ Aᵢ ⊗ᵣ N with pairwise agreement in Aᵢ ⊗ᵣ (Aⱼ ⊗ᵣ N). The index type is finite and the product of the Aᵢ is faithfully flat over R.
- `Module.Descent.tmul_one_eq_lTensor_mk_of_pushout` turns agreement in P ⊗ᵣ N into the tensor cocycle equation. It takes an R-linear equivalence from A ⊗ᵣ B to P that sends pure tensors to products of the images under the two algebra maps.
- `Module.Descent.existsUnique_forall_tmul_one_eq` combines these results. Given such an equivalence for each pair i, j and agreement over every overlap Pᵢⱼ, there is a unique n inducing all the xᵢ.

For a single algebra, faithful flatness detects vanishing in the quotient of A ⊗ᵣ N by the image of N. Tensor products commute with the finite product by `TensorProduct.piLeft` and `TensorProduct.piRight`, and faithful flatness of that product gives uniqueness.

Stacks Project, Tag 023M and Tag 03DX.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Descent/FiniteTensorDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
