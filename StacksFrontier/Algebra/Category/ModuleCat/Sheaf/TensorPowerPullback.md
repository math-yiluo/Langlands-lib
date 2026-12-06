# Pullback of integer tensor powers

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X → Y` of ringed spaces and an invertible `𝒪_Y`-module sheaf L, `Stacks.TensorPowerPullback.pullbackIntPowIso` gives
`f^*(L^(⊗n)) ≅ (f^*L)^(⊗n) (n ∈ ℤ).`
The instances `instIsEquivalenceTensorRightInvertible` and `instIsEquivalenceTensorRightPullback` record that right tensoring by L and by `f^*L` are equivalences, so negative powers in this statement use their chosen quasi-inverses. `pullbackTensorFactorIso` is the canonical isomorphism `f^*(M ⊗ L) ≅ f^*M ⊗ f^*L` for each module sheaf M, `tensorFactorComparison` packages it as a tensor comparison, and `pullbackUnitSheafIso` identifies `f^*𝒪_Y` with `𝒪_X`. Applying `Stacks.SheafOfModules.TensorPower.mapTensorPowerIso` to these data gives the comparison; negative powers use the equivalences' unit and counit. `pullbackIntPowIso_zero` identifies the comparison in degree zero with the structure-sheaf isomorphism. `isSheafStructure` names the sheaf condition on the structure presheaf in the form these constructions take. This is a comparison in each degree separately; compatibility with multiplication of powers is not treated.

The module docstring also announces the degree-one description of the comparison and the invertibility of all integral powers of `f^*L`; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.TensorPowerPullback.isInvertible_pullback_intPow`, `Stacks.TensorPowerPullback.pullbackIntPowIso_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
