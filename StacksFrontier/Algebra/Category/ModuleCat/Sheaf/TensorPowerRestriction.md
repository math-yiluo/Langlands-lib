# Transport of integral tensor powers by a functor

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be a functor between categories of module sheaves on two ringed sites, each with weak sheafification of abelian groups and locally bijective weak equivalences. Fix a module sheaf L on the source and assume right tensoring by L and by `F(L)` are equivalences in their respective categories. In `Stacks.SheafOfModules.TensorPower`, `TensorComparison` asks for an isomorphism `F(M ⊗ L) ≅ F(M) ⊗ F(L)` for each M, without requiring naturality. Given this family and `u : F(𝒪) ≅ 𝒪′`, `mapTensorPowerIso` gives
`F(L^(⊗n)) ≅ F(L)^(⊗n) (n ∈ ℤ).`

The construction intertwines the integer iterates of the two right-tensor equivalences at `𝒪`, using the quasi-inverses for negative iterates, and then applies the target iterate to u. `mapTensorPowerIso_zero` is u; `mapTensorPowerIso_one` is the tensor comparison at `𝒪` followed by `u ⊗ 1_(F(L))`. The objectwise assumption yields these isomorphisms without asserting their compatibility with multiplication between degrees.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
