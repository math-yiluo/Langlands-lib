# Vanishing on the source from vanishing of higher direct images

Module `StacksFrontier.AlgebraicGeometry.LerayAffineBase.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of schemes. `hdi f q F` is the higher direct image Rᑫf_*F, Mathlib's ℕ-indexed right derived functor of the pushforward. `pushDelta f` and `secDelta Z` are the long exact sequences of the higher direct images and of cohomology on Z, as cohomological δ-functors; by `secDelta_functor` the degree-n part of the latter is Hⁿ(Z, -). For a cohomological δ-functor and a short exact sequence 0 → X₁ → X₂ → X₃ → 0, `isZero_obj_X₃`, `isZero_obj_X₁_succ` and `isZero_obj_X₂` deduce the vanishing of a term of the long exact sequence from that of its two neighbours.

For an injective module I, `isZero_hdi_injective` and `isZero_hgroup_injective` give Rᑫ⁺¹f_*I = 0 and Hᵖ⁺¹(X, I) = 0, and `isZero_hgroup_pushforward_injective` and `isZero_hgroup_hdi_zero_injective` show that f_*I, and so R⁰f_*I, has no cohomology in positive degrees on Y (Tag 01EX).

`HasAcyclicDirectImages f F` asks that Hᵖ(Y, Rᑫf_*F) = 0 for all q and all p > 0. Take a short exact sequence 0 → F → I → Q → 0 with I injective. `isIso_pushDelta_δ` and `hdiδIso` make the connecting morphism Rᑫ⁺¹f_*Q ⟶ Rᑫ⁺²f_*F an isomorphism, so `isZero_hdi_X₃_of_isZero_hdi_X₁` lowers the vanishing bound by one on Q. `isZero_hgroup_succ_of_isZero_hgroup` deduces Hᵐ⁺¹(X, F) = 0 from Hᵐ(X, Q) = 0, and `hasAcyclicDirectImages_X₃` passes the acyclicity hypothesis from F to Q, splitting the four-term exact sequence 0 → f_*F → f_*I → f_*Q → R¹f_*F → 0 through a cokernel.

By induction, `isZero_hgroup_of_isZero_hdi` shows: if F has acyclic direct images and Rᑫf_*F = 0 for all q ≥ n with q > 0, then Hᵖ(X, F) = 0 for all p ≥ n with p > 0. The case n = 0, where all higher direct images vanish, is Tag 01F4 (1). For Y affine, f quasi-compact and quasi-separated and F quasi-coherent, `hasAcyclicDirectImages_of_isAffine` proves the acyclicity hypothesis, the higher direct images being quasi-coherent and so acyclic on an affine scheme. `isZero_hgroup_of_isZero_rightDerivedPlus` is the resulting statement, with the vanishing of the higher direct images given in the ℤ-indexed `rightDerivedPlus` form.

The vanishing bound for the twists on Proj of a Noetherian graded ring that Tag 0B5Q needs, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LerayAffineBase/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 21 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.LerayAffineBase.exists_isZero_hgroup_twist`, `Stacks.AlgebraicGeometry.LerayAffineBase.exists_isZero_hgroup_twist_of_step`, `Stacks.AlgebraicGeometry.LerayAffineBase.pushDelta_functor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
