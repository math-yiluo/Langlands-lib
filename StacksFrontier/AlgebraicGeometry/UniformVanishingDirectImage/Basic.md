# Uniform cohomology vanishing on preimages of a basis

Module `StacksFrontier.AlgebraicGeometry.UniformVanishingDirectImage.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact quasi-separated morphism f : X → S with S quasi-compact, `exists_affine_cover_data` chooses a finite affine open cover S₀ j of S, finite affine open covers U j i of each f⁻¹(S₀ j), and a common d such that, for every nonempty index set s of one such cover, the intersection of the U j i, i ∈ s, has an affine open cover by c opens with |s| + c − 1 ≤ d. Quasi-separatedness makes these intersections quasi-compact, and there are finitely many to bound.

`exists_isBasis_affine_cover_preimage_of_commSq` transfers such cover data along a commutative square pr ≫ f = f' ≫ g, assuming that pr⁻¹(A) ∩ f'⁻¹(V) is affine whenever A ⊆ f⁻¹(S₀ j) and V ⊆ g⁻¹(S₀ j) are affine opens: the affine opens of S' lying in a single g⁻¹(S₀ j) form a basis, and over each such V the opens pr⁻¹(U j i) ∩ f'⁻¹(V) cover f'⁻¹(V) with the same bound d. For the identity square the hypothesis holds because S₀ j is affine. Applying the finite-cover cohomology estimate over each f⁻¹(V) proves `exists_isBasis_isZero_cohomology_preimage`: there are a basis B of the opens of S and one n with Hᵖ(f⁻¹(V), F) = 0 for all V ∈ B, p ≥ n and quasi-coherent 𝒪_X-modules F.

The module docstring also announces the vanishing of higher direct images, uniform under base change (part (3) of Tag 01XJ), and the vanishing criterion read off affine coverings of the preimages of a basis; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/UniformVanishingDirectImage/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_uniform_isZero_rightDerived_pushforward`, `AlgebraicGeometry.isZero_rightDerivedPlus_pushforward_of_affine_cover_bound`, `AlgebraicGeometry.isZero_rightDerivedPlus_pushforward_of_commSq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
