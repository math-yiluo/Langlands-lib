# Hom complexes and the tensor–Hom map on cochains

Module `StacksFrontier.Homology.HomComplex.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an `R`-linear preadditive category, `HomComplexR` has degree `n` term `Cochain L M n = ∏ₚ Hom(Lᵖ, Mᵖ⁺ⁿ)`, with the Hom differential `δ α = d_M ∘ α − (−1)ⁿ α ∘ d_L`. `precomp` and `postcomp` act on the two variables by morphisms of complexes.

For complexes of modules over a commutative ring, `Phiv` sends `β ∈ Kⁿ` to the degree-`n` cochain `y ↦ β ⊗ y` from `L` to the total complex `K ⊗ L`, using the appropriate inclusion of the tensor summand. `δ_phiv` checks that the terms involving `d_L` cancel in the Hom differential, so that `δ (Phiv β) = Phiv (d_K β)` and these maps assemble to the morphism of complexes `Phi : K ⟶ HomComplexR R L (K ⊗ L)`. `Phi_natural_mixed` compares postcomposing with `f ⊗ g` for `f : K ⟶ K'`, `g : L ⟶ L'` to applying `f` to `β` and precomposing with `g`: both give `f(β) ⊗ g(y)`. `Phi_dinatural_L` is the case `f = 𝟙 K`, accounting for `L` occurring both covariantly and contravariantly. The module docstring also lists naturality in `K` alone as a result; it is not in the file, though it is the case `g = 𝟙 L` of `Phi_natural_mixed`.

Reference: Stacks Tag [0A62](https://stacks.math.columbia.edu/tag/0A62).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A62](https://stacks.math.columbia.edu/tag/0A62) | `Phi` |  |
| [0A62](https://stacks.math.columbia.edu/tag/0A62) | `Phi_natural_mixed` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 35 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.HomComplex.TensorHomMap.Phi_natural_K`, `Stacks.HomComplex.TensorHomMap.Phi_natural_K_assoc`, `Stacks.HomComplex.TensorHomMap.phi`, `Stacks.HomComplex.TensorHomMap.phi_dinatural_L`, `Stacks.HomComplex.TensorHomMap.phi_f_apply`, `Stacks.HomComplex.TensorHomMap.phi_natural_K`, `Stacks.HomComplex.TensorHomMap.phi_natural_mixed`, `Stacks.HomComplex.TensorHomMap.phiv`, `Stacks.HomComplex.TensorHomMap.phivLin`, `Stacks.HomComplex.TensorHomMap.phiv_v`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CochainComplex.ιTensorObj_d` is `CochainComplex.stacks_ιTensorObj_d` here; `CochainComplex.ιTensorObj_d_assoc` is `CochainComplex.stacks_ιTensorObj_d_assoc` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
