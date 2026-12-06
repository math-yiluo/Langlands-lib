# The induced cohomology filtration and weak convergence

Module `StacksFrontier.Algebra.Homology.SpectralSequence.FilteredComplex.Basic.InducedFiltration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `K : FilteredObject (CochainComplex C ℤ) ℤᵒᵖ` be a cochain complex in an abelian category with a decreasing filtration by subcomplexes `FᵖK`. The `p`-th step of the induced filtration on `Hⁿ(K)` is the image of `Hⁿ(FᵖK) → Hⁿ(K)`. `sub_image_homologyMap` identifies its inverse image among the cycles, read inside `Kⁿ`, with `Ker(dⁿ) ⊓ Fᵖ Kⁿ ⊔ Im(dⁿ⁻¹)`: classes in the image lift to cycles of `FᵖK` up to boundaries of `K`.

Fix `p` and `n`. Supply `Z` as the greatest lower bound of the subobjects `Fᵖ Kⁿ ⊓ (dⁿ)⁻¹(F^(p+r) Kⁿ⁺¹) ⊔ F^(p+1) Kⁿ` and `B` as the least upper bound of `Fᵖ Kⁿ ⊓ dⁿ⁻¹(F^(p-r) Kⁿ⁻¹) ⊔ F^(p+1) Kⁿ`, for `r : ℕ`. With given maps `a` and `b` from the cycles lying in `Fᵖ Kⁿ` to `Z` and to `Fᵖ Hⁿ(K)`, `weakly_converges_iff` says that an isomorphism `Z/(B ⊓ Z) ≅ grᵖ Hⁿ(K)` compatible with `a` and `b` exists exactly when `Z = Ker(dⁿ) ⊓ Fᵖ Kⁿ ⊔ F^(p+1) Kⁿ` and `B = Im(dⁿ⁻¹) ⊓ Fᵖ Kⁿ ⊔ F^(p+1) Kⁿ`. The reverse implication is the quotient comparison for filtered cycle and boundary subobjects; the forward implication uses the compatible isomorphism to force surjectivity from cycle classes and vanishing of the boundary classes. The extrema enter as hypotheses; no spectral sequence object is needed.

Along the way the file proves general lemmas: a cycle of a complex lying in a subcomplex `L` is a cycle of `L` (`exists_liftCycles`); those cycles map onto the image of `Hⁿ(L) → Hⁿ(K)` (`exists_epi_comp_image_ι_homologyMap`); the cycles are `Ker(dⁿ)` (`mk_iCycles`); and, for a subobject `w : Y → X` and a quotient `π : Y → H`, a family of subobjects of `H` with nonempty index type has greatest lower bound `⊥`, or least upper bound `⊤`, exactly when the corresponding family in `X` has greatest lower bound the image of `Ker(π)`, or least upper bound `Y` (`isGLB_bot_iff_isGLB_exists_kernelSubobject`, `isLUB_top_iff_isLUB_mk`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [012R](https://stacks.math.columbia.edu/tag/012R) | `sub_image_homologyMap` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Basic/InducedFiltration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 36 are kept. The 5 left out are not needed by the results for which the extract is made: `comp_cokernel_π_image_preComp_eq_zero_of_factors_sup`, `exists_comp_image_ι_homologyMap`, `exists_epi_of_ker_le`, `isGLB_factors_of_comp_eq_zero`, `isLUB_le_isGLB_of_comp_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
