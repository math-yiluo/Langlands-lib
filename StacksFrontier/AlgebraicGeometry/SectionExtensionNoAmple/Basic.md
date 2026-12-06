# Extending sections after twisting, without ampleness

Module `StacksFrontier.AlgebraicGeometry.SectionExtensionNoAmple.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be invertible and F quasi-coherent. Suppose finitely many affine opens V_i cover X, have quasi-compact pairwise intersections, and each lies in the nonvanishing open of a global section of L^N. On the nonvanishing open U of another section of L^N, `exists_tensorSection_of_quasiCompact_cover` extends any t in Γ(U,F) after twisting: for a multiple p of N it gives global σ in L^p and τ in F ⊗ L^p, with X_σ = U and τ|_U = t ⊗ σ|_U.

Trivialize on each V_i using the corresponding section of L^N, clear denominators to extend the local pieces, then kill their differences on quasi-compact overlaps by a common further power and glue. For X quasi-compact and quasi-separated, `exists_tensorSection_of_hasPointwiseNonvanishing` obtains the cover when every point has a nonvanishing section of some positive power and U comes from a section of positive degree n. The resulting p is divisible by n. This does not require L ample; `exists_tensorPow_tensorSection_of_hasPointwiseNonvanishing` uses the integer-power convention at nonnegative exponents.

The pointwise hypothesis `HasPointwiseNonvanishing L` is an extra assumption beyond Tag 01PW, and σ need not be a power of the given section. The module docstring also announces that ampleness implies this hypothesis, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionExtensionNoAmple/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SectionExtensionNoAmple.hasPointwiseNonvanishing_of_isAmple`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
