# Smoothness of affine space over any scheme

Module `StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineSpaceBundleSmooth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme T and `r ∈ ℕ`, the projection 𝔸(r; T) → T of affine r-space is smooth of relative dimension r (`Stacks.Chow.smoothOfRelativeDimension_affineSpaceOver`). Over the terminal scheme, use standard smoothness of a polynomial ring in r variables over `ℤ`. The general projection is its base change along the morphism from T to the terminal scheme and inherits smoothness of that relative dimension. The coordinate index is a universe lift of `Fin r`; no hypothesis on T is imposed.

The module docstring also announces that affine-space bundles are smooth and that the zero section of a line bundle is a relative effective Cartier divisor; neither result is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/AffineBundle/AffineSpaceBundleSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Chow.smoothOfRelativeDimension_of_isAffineSpaceBundle`, `Stacks.LineBundle.Situation.isRelativeEffectiveCartierDivisor_ker_zeroSection`, `Stacks.LineBundle.Situation.smoothOfRelativeDimension_totalSpaceToBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
