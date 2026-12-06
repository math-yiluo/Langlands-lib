# Separating the support of a coherent module

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.SupportSeparation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The declarations are in the namespace `Stacks.AlgebraicGeometry.HigherDirectImageCoherent`. Let X be a scheme, I and J ideal-sheaf data on X, n ∈ ℕ, and `I ^ n • F` the subsheaf `idealPowerMultiple I n F`.

- `idealPowerMultiple_eq_bot_of_forall_smul_eq_zero`: for quasi-coherent M, `I ^ n • M = 0` as soon as, on every affine open U, every element of `I(U)ⁿ` kills every section of M over U.
- `idealPowerMultiple_toSheafOfModules_eq_bot_of_mul`: for quasi-coherent F, if `(I * J) ^ n • F = 0` then `J ^ n • (I ^ n • F) = 0`. Over an affine open the sections of `I ^ n • F` are `I(U)ⁿ • Γ(F, U)`, and `J(U)ⁿ I(U)ⁿ = ((IJ)(U))ⁿ`.
- `idealPowerMultiple_cokernel_eq_bot`: for quasi-coherent F, `I ^ n` kills the quotient `F / I ^ n • F`, since over an affine open the quotient map is surjective on sections. Private instances supply the epimorphism of the cokernel projection and the quasi-coherence of cokernels and of `I ^ n • F`.

Let X be Noetherian and F coherent with support `Z ∪ Z'` for closed sets Z, Z'.

- `exists_submodule_supp_subset_of_supp_eq_union`: there is a submodule N of F, with monomorphic inclusion, such that N and `F / N` are coherent, N is supported in Z′ and `F / N` in Z.
- `exists_shortExact_coherent_of_supp_eq_union` (Tag 01YD): equivalently, a short exact sequence `G' ⟶ F ⟶ G` of coherent modules with F itself as middle term, `Supp G' ⊆ Z'` and `Supp G ⊆ Z`.

Proof: let I and J be the vanishing ideals of Z and Z′. The support of F lies in that of `I * J`, so `(I * J) ^ n • F = 0` for some n (Tag 01Y9), and N = `I ^ n • F`. The two lemmas above show that `J ^ n` kills N and `I ^ n` kills `F / N`, which bounds their supports. Only containment of supports is asserted.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01YD](https://stacks.math.columbia.edu/tag/01YD) | `exists_shortExact_coherent_of_supp_eq_union` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/SupportSeparation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
