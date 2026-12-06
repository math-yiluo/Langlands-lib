# Degreewise pullback preserves approximations of K-flat complexes

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlatAndDerivedPullback.PullbackOfApproximations`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces, with one universe u, and let α : R → P be a morphism of K-flat complexes of 𝒪_Y-modules that is an approximation in degrees > m: Hʲ(α) is an isomorphism for j > m and Hᵐ(α) is surjective.

## Main results

- `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.homologyBounds_modulePullback`: the degreewise pullback f^*α is again an approximation in degrees > m. It takes the structure `PullbackKFlatInput` as an argument, which `pullbackKFlatInput` in `ResolvingDatumUnconditional` supplies.
- `flatProperty Y` is flatness of 𝒪_Y-modules as a property of objects. `containsZero_flatProperty` says that the zero module is flat (tensoring with it is the zero functor), and `exists_flat_epi` that every 𝒪_Y-module is a quotient of a flat one; these are the two inputs Tag 05T7 needs.
- `isIso_homologyFunctor_map_Q_map_iff` and `epi_homologyFunctor_map_Q_map_iff`: in an abelian category with a derived category, Hⁱ of the class of a morphism of complexes in the derived category is an isomorphism (resp. epimorphism) exactly when Hⁱ of the morphism is. `epi_iff_of_isIso_sq` is the categorical lemma behind the second.

## Proof of the main result

The hypotheses say that the mapping cone C of α has no cohomology in degrees ≥ m. Tag 05T7, applied to the flat modules, gives a quasi-isomorphism F → C from a complex F with flat terms that vanishes in degrees > m - 1; F is K-flat by `kFlat_of_boundedAbove_of_flat`, and C is K-flat as the cone of a map of K-flat complexes. The second field of `PullbackKFlatInput` makes f^*F → f^*C a quasi-isomorphism, and f^*F still vanishes in degrees > m - 1. Since f^*C is the cone of f^*α, the distinguished triangle of f^*α gives the conclusion. The translation between "the third vertex of a distinguished triangle is ≤ m - 1" and "the first map is an approximation in degrees > m" is taken from `DerivedCategory.TriangleApproximation`.

## Watch for

The main result is stated for complexes only; its proof works in Mathlib's standard model of the derived category, set by the local instance `HasDerivedCategory.standard`. The docstring describes this as the step of Tag 09U7 that pushes base change through the approximation of Tag 05TC, and also cites Tag 06YQ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlatAndDerivedPullback/PullbackOfApproximations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
