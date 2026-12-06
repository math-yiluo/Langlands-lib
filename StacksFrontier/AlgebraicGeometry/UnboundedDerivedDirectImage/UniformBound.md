# A uniform upper cohomological bound for derived direct image

Module `StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.UniformBound`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ S quasi-compact and quasi-separated with S quasi-compact, `exists_isZero_hgroup_preimage_isBasis` gives a basis ℬ of affine opens of S and a common bound N such that Hᵖ(f⁻¹V, M) = 0 for every V ∈ ℬ, every p ≥ N and every quasi-coherent 𝒪_X-module M. The proof takes a finite affine cover S₀, …, S_m of S, finite affine covers U_ji of each f⁻¹(S_j), and ℬ the affine opens contained in some S_j; N bounds |J| plus the affine covering number of the intersections of the U_ji, i ∈ J, and the Mayer–Vietoris estimate over f⁻¹V gives the vanishing. That intersecting with f⁻¹V keeps these covering numbers bounded rests on `IsAffineOpen.inf_preimage`: an affine open of X over an affine open B of S meets the preimage of an affine V ⊆ B in an affine open.

`preimageSectionsOver` is sections over f⁻¹V with scalars restricted to Γ(V, 𝒪_S); it is additive and preserves countable products, and `derivedPreimageSectionsOver` is its unbounded right derived functor. `isZero_rightDerivedPlus_preimageSections_of_isZero_hgroup'`: if H^q(f⁻¹V, M) = 0, the degree-q derived functor of `preimageSectionsOver` vanishes at M (in negative degrees it vanishes anyway); the proof forgets to abelian groups, where the derived functors are the cohomology groups.

`exists_isZero_homology_derivedPushforward` gives one integer N such that for every E in D(𝒪_X) with quasi-coherent cohomology sheaves and every b with E in degrees ≤ b, H^m(Rf_*E) = 0 for m ≥ b + N. On each V ∈ ℬ the derived sections over f⁻¹V of E lie in degrees ≤ b + N − 1, and a cohomology sheaf of Rf_*E vanishes once these do over a basis. No lower bound on E is assumed. The module docstring names Tag 08D5 part (2), the case b = 0, as a separate result; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/UnboundedDerivedDirectImage/UniformBound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isZero_homology_derivedPushforward_of_isLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
