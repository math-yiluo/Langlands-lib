# Tensoring a Hom complex

Module `StacksFrontier.Homology.HomComplex.TensorHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `K`, `L`, `M` cochain complexes of `R`-modules indexed by `ℤ`, with Hom complex `HomComplexR R M L` (degree `n`: the cochains `Cochain M L n`) and total tensor product `K ⊗ L`. The file constructs the canonical morphism of complexes

`theta K L M : K ⊗ HomComplexR R M L ⟶ HomComplexR R M (K ⊗ L)`, written `Θ : Tot(K ⊗ Hom^•(M, L)) ⟶ Hom^•(M, Tot(K ⊗ L))` (Tag 0BYM).

## Main definitions and results

- `canonicalC A B C : A ⊗_R Hom_R(C, B) →ₗ Hom_R(C, A ⊗_R B)`, with `canonicalC_apply`: `c(a ⊗ φ)(x) = a ⊗ φ(x)`.
- `HomComplexR_d_v`: the differential of the Hom complex on components, `d(z)^{p,q} = z^{p,q−1} ≫ d_L + (−1)^{n+1} (d_M ≫ z^{p+1,q})` for `z` of degree `n`.
- `HomCxMapDeg` and `HomCxMap M M' L L' f g : Hom^•(M, L) ⟶ Hom^•(M', L')` for `f : M' ⟶ M`, `g : L ⟶ L'`, acting by `z ↦ f ≫ z ≫ g` (`HomCxMapDeg_v`); it commutes with the differentials (`HomCxMap_comm`), and `HomCxMap_id`, `HomCxMap_comp` (with `HomCxMapDeg_comp`) give functoriality.
- `thetaBilin` and `thetaDeg`: the degree-`n` component of `Θ`, defined on each summand `K^p ⊗ Hom^q(M, L)` from `c`. `theta_apply`: for `p + q = n` and `a + n = b`, the `(a, b)`-component of `Θ(x ⊗ φ)` sends `m ∈ M^a` to `ι_{p, b−p}(x ⊗ φ^{a, b−p}(m))`.
- `tensorObj_ι_d`: on the summand `K^p ⊗ L^s` the differential of `K ⊗ L` is `d_K ⊗ 1 + (−1)^p (1 ⊗ d_L)`.
- `thetaDeg_comm`: the components commute with the differentials, so `theta` is a morphism of complexes. The proof checks this on elementary tensors `x ⊗ φ` and on each component, using `theta_apply`, `HomComplexR_d_v`, `tensorObj_ι_d` and the sign identity `(−1)^{i+1} = (−1)^p (−1)^{q+1}`.
- `theta_natural_L` (Tag 0BYM): naturality in `L`: for `gL : L ⟶ L'`, `Θ ≫ HomCxMap (𝟙 M) (K ◁ gL) = (K ◁ HomCxMap (𝟙 M) gL) ≫ Θ`.

## Watch for

Only naturality in `L` is proved; the module docstring also announces naturality in `K` and in `M`, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYM](https://stacks.math.columbia.edu/tag/0BYM) | `theta` |  |
| [0BYM](https://stacks.math.columbia.edu/tag/0BYM) | `theta_natural_L` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/TensorHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 20 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.HomComplex.TensorHomComparison.HomComplexR_X`, `Stacks.HomComplex.TensorHomComparison.HomComplexR_v_stacks_index`, `Stacks.HomComplex.TensorHomComparison.theta_natural_K`, `Stacks.HomComplex.TensorHomComparison.theta_natural_M`, `Stacks.HomComplex.TensorHomComparison.whiskerRight_f_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
