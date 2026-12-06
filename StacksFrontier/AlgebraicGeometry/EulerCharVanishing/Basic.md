# Finite affine-cover cohomology vanishing and Euler characteristic

Module `StacksFrontier.AlgebraicGeometry.EulerCharVanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme whose diagonal over the terminal object is affine, and F a quasi-coherent module on X. The theorem `isZero_Hgroup_of_finite_affine_cover` proves that if an open W is the union of t affine opens, the cohomology `Hgroup` of F over W vanishes in every degree n ≥ t; `isZero_H'_of_finite_affine_cover` is the same statement for Mathlib's `Sheaf.H'` of the underlying abelian sheaf.

The two spellings of cohomology are compared by `isZero_Hgroup_iff_isZero_H'`. The induction on t works with `Sheaf.H'`. For t = 0 the open W is empty and the cohomology vanishes in every degree (`isZero_H'_bot`); for t = 1 it is Serre vanishing on an affine open (`isZero_H'_of_isAffineOpen`). Otherwise W = A ∪ B with B the first affine open and A the union of the others; A ∩ B is covered by the affine opens Vᵢ ∩ B, which are affine because the diagonal is affine, and the Mayer–Vietoris sequence Hⁿ⁻¹(A ∩ B) ⟶ Hⁿ(W) ⟶ Hⁿ(A) ⊕ Hⁿ(B) gives the vanishing.

The lemma `exists_fin_affine_cover_of_isCompact` gives a finite affine cover, indexed by `Fin t`, of any quasi-compact open. `isZero_cohomologyOverField_of_isZero_Hgroup` passes vanishing of `Hgroup` over the whole space to the k-vector space `cohomologyOverField`. For f : X ⟶ Spec k proper, `exists_isZero_cohomologyOverField_of_isProper` gives one degree N beyond which the cohomology of every quasi-coherent module on X vanishes: properness gives quasi-compactness and separatedness, hence an affine diagonal and a finite affine cover.

For f proper and a short exact sequence 0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0 of coherent modules, `eulerCharacteristic_add_of_shortExact_of_finiteDimensional` proves χ(X, ℱ₂) = χ(X, ℱ₁) + χ(X, ℱ₃), assuming only that every Hⁿ(X, ℱ₁) and Hⁿ(X, ℱ₃) is finite-dimensional over k. It combines the uniform bound with the imported `eulerCharacteristic_add_of_shortExact_of_outer`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XI](https://stacks.math.columbia.edu/tag/01XI) | `isZero_Hgroup_of_finite_affine_cover` | finite-cover form |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 2.5.2 | `eulerCharacteristic_add_of_shortExact_of_finiteDimensional` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EulerCharVanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
