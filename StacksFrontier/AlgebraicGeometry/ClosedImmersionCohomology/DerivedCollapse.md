# Splitting a composite of right derived functors

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.DerivedCollapse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : A → B` and `G : B → D` be additive functors between abelian categories, with enough injectives in `A` and `B`. Suppose `F` takes each injective object to a right-acyclic object for `G`. Then `isIso_derivedComposition`: the canonical comparison from the bounded-below right derived functor of `G ∘ F` to the composite of the bounded-below right derived functors is invertible, by the criterion of [Tag 015M](https://stacks.math.columbia.edu/tag/015M). This does not require that `F` preserve injectives or that it be exact.

If `F` is also exact, its bounded-below right derived functor sends an object concentrated in degree zero to its image under `F` concentrated in degree zero (`singleFunctorIso`). Evaluating the comparison on such objects and taking degree-`n` cohomology gives `rightDerivedCompIsoOfAcyclic`, the natural isomorphism `Rⁿ(G ∘ F) ≅ (RⁿG) ∘ F` of Mathlib's ℕ-indexed right derived functors, for every `n`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersionCohomology/DerivedCollapse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
