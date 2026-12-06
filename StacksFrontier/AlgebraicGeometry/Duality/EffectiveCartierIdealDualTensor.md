# Perfectness of the divisor quotient and its tensor-dual formula

Module `StacksFrontier.AlgebraicGeometry.Duality.EffectiveCartierIdealDualTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site `X : RingedSite.{u, u, u}`, an invertible sheaf placed in one degree is a perfect complex (`AlgebraicGeometry.RingedSite.isPerfectComplex_single_of_isInvertible`), hence a perfect object of D(O) at any model `HasDerivedCategory.{d}` (`AlgebraicGeometry.RingedSite.isPerfect_singleFunctor_of_isInvertible`). The proof uses the covering sieve `AlgebraicGeometry.RingedSite.summandSieve` on which the sheaf is a direct summand of a finite free sheaf, and `AlgebraicGeometry.RingedSite.isStrictlyPerfect_single`. The cone of a map between two single-degree complexes whose terms are locally direct summands of finite free sheaves (their summand sieves covering every object) is a perfect complex, by working on the intersection of the two sieves (`AlgebraicGeometry.RingedSite.isPerfectComplex_mappingCone_single`). For a short exact sequence with invertible first and second terms, this cone represents the quotient in degree zero, which is therefore perfect (`AlgebraicGeometry.RingedSite.isPerfect_singleFunctor_of_shortExact_isInvertible`).

For an effective Cartier divisor `i : D ⟶ X` on a scheme, with D(𝒪_X) at the local instance `HasDerivedCategory.standard`, this gives `Stacks.Divisors.isPerfect_singleFunctor_idealShortComplex_X₃` for `i_*𝒪_D`. The tensor-dual isomorphism for a perfect source, together with `Stacks.Divisors.idealDerivedSheafHomIso` for the derived dual of `i_*𝒪_D`, then gives `Stacks.Divisors.divisorQuotientDualTensorIso`, identifying `R𝓗om_{𝒪_X}(i_*𝒪_D, K)` with `K ⊗ᴸ (i_*N)[−1]` for every object `K` of D(𝒪_X), where `N = i^*𝒪_X(D)`. The same comparison at the invertible ideal sheaf itself is `Stacks.Divisors.idealDualTensorIso`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierIdealDualTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
