# Multiplication from the tensor product into an ideal-power multiple

Module `StacksFrontier.AlgebraicGeometry.Coherent.HomColimit.IdealPowTensorSmul`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme, I ideal-sheaf data on X, n a natural number and G an `𝒪_X`-module.

`Submodule.exists_sum_smul_of_mem_smul`: for an ideal J of a commutative ring R and a submodule N, every element of `J • N` is a finite sum `∑ aⱼ • gⱼ` with every `aⱼ ∈ J`.

For a morphism φ : A ⟶ `𝒪_X`, `smulToModule φ G : A ⊗_{𝒪_X} G ⟶ G` is `φ ⊗ 𝟙` followed by the left unitor; `smulToModule_app_toTensorSheafSection` says it sends a local pure tensor `a ⊗ g` to `φ(a) • g`. With `idealPowInclusion : Iⁿ ⟶ 𝒪_X` this gives the multiplication `idealPowTensorToModule : Iⁿ ⊗_{𝒪_X} G ⟶ G`.

`exists_mem_idealPowerMultiple_idealPowTensor`: locally, every value of this multiplication lies in the subsheaf `Iⁿ G`, since on a small affine open a tensor section is a finite sum of pure tensors. Hence it factors as `idealPowTensorToSmul : Iⁿ ⊗_{𝒪_X} G ⟶ Iⁿ G`, and `val_idealPowTensorToSmul_app` says that, read in G, its value is the product.

For G quasi-coherent, `exists_sum_smul_of_mem_idealPowerMultiple` writes a section of `Iⁿ G` over an affine open V as `∑ aⱼ • gⱼ` with `aⱼ ∈ I(V)ⁿ`. The matching sum of pure tensors is a local preimage, so `epi_idealPowTensorToSmul` shows that `idealPowTensorToSmul` is an epimorphism. This is local surjectivity, not surjectivity on every open.

The module docstring also announces that the kernel `𝒦` of this epimorphism satisfies `Iⁿ 𝒦 = 0` (a step of Tag 01YB); that result is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/IdealPowTensorSmul.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 11 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPowTensorToSmul_ι`, `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPowTensorToSmul_ι_assoc`, `Stacks.AlgebraicGeometry.IdealPowerColimit.smul_comm_idealPow`, `Stacks.AlgebraicGeometry.IdealPowerColimit.smul_eq_zero_of_idealPowTensorToModule_eq_zero`, `Stacks.AlgebraicGeometry.IdealPowerColimit.smul_eq_zero_of_idealPowTensorToSmul_eq_zero`, `Stacks.AlgebraicGeometry.IdealPowerColimit.smul_toTensorSheafSection`, `Stacks.AlgebraicGeometry.IdealPowerColimit.smul_toTensorSheafSection_idealPow`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
