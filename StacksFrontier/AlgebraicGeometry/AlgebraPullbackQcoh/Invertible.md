# Pullback preserves quasi-coherent algebra sheaves

Module `StacksFrontier.AlgebraicGeometry.AlgebraPullbackQcoh.Invertible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `g : T ⟶ S` and a sheaf `A` of commutative `𝒪_S`-algebras, `isIso_comparison` proves that the canonical comparison from the pullback of the underlying module of `A` to the underlying module of `g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T` is invertible. The statement requires no quasi-coherence or flatness.

At every `t ∈ T`, `sourceStalkEquiv` and `targetModel` identify both stalks with `𝒪_{T,t} ⊗_{𝒪_{S,g(t)}} A_{g(t)}`, with scalars via the stalk map of `g`. On `1 ⊗ germ a` the source identification followed by the comparison agrees with the target identification, by the comparison formula on module-unit germs. These tensors determine an `𝒪_{T,t}`-linear map, giving `comparisonStalkMap_comp`; hence all stalk maps are bijective, and the comparison is an isomorphism. If `A` is quasi-coherent, pullback of its underlying module is quasi-coherent, so `algebraPullback_isQuasicoherent` gives the same property for the pullback algebra.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AlgebraPullbackQcoh/Invertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
