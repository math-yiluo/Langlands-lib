# Regularity and smoothness of a zero scheme from a nonzero first-order equation

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.ZeroSchemeStalkRegular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be invertible on X, s a global section, and `z ∈ Z(s)` with image `y ∈ X`. If `𝒪_(X, y)` is regular and the germ of s is outside `𝔪_y²L_y`, `isRegularLocalRing_stalk_zeroScheme_of_notMem_maximalSqSmul` gives regularity of `𝒪_(Z(s), z)`. A local frame presents the stalk as a quotient by one equation in `𝔪_y \ 𝔪_y²`; the regular-local-ring quotient criterion applies.

For `Z(s) → Spec k` locally of finite type, `smoothAt_zeroScheme_of_notMem_maximalSqSmul` deduces smoothness at z under the same regularity and jet hypotheses if the induced residue field extension `κ(z)/k` is separable in the Stacks sense. The `smoothAt_zeroScheme_of_notMem_maximalSqSmul_of_perfectField` form supplies this hypothesis when k is perfect. Both pass from regularity of `𝒪_(Z(s), z)` to smoothness through `smoothAt_iff_isRegularLocalRing_stalk`; smoothness here is the library's `InfinitesimalLifting.SmoothAt`. `isRegularLocalRing_stalk_of_iso` transports regularity along the stalk isomorphism of an isomorphism of schemes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/ZeroSchemeStalkRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.smoothAt_fiberι_of_notMem_maximalSqSmul`, `AlgebraicGeometry.smoothAt_zeroScheme_of_notMem_maximalSqSmul_of_isAlgClosed`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
