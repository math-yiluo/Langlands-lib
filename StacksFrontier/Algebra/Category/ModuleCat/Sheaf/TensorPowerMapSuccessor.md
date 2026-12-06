# Successor compatibility of tensor-power transport

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerMapSuccessor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be a functor between module-sheaf categories on two ringed sites with weak sheafification of abelian groups and locally bijective weak equivalences. Assume right tensoring by L and by `F(L)` are equivalences, give a `TensorComparison`, that is objectwise isomorphisms `α_M : F(M ⊗ L) ≅ F(M) ⊗ F(L)`, and give `u : F(𝒪) ≅ 𝒪′`. Write `c_n` for `mapTensorPowerIso` and `s_n^L : L^(⊗n) ⊗ L ≅ L^(⊗(n + 1))` for `tensorPowerSuccIso`. Then `Stacks.SheafOfModules.TensorPower.mapTensorPowerIso_tensorPowerSuccIso` proves
`c_(n + 1) ∘ F(s_n^L) = s_n^(F(L)) ∘ (c_n ⊗ 1_(F(L))) ∘ α_(L^(⊗n))`
for every `n ∈ ℤ`, as an equality of forward maps. The proof composes the successor square for intertwining iterates of equivalences with naturality of the target successor isomorphism at u. No naturality of the family `α_M` is assumed; the result concerns the successor comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerMapSuccessor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
