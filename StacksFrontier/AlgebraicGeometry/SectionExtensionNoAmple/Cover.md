# Finite affine covers inside nonvanishing opens

Module `StacksFrontier.AlgebraicGeometry.SectionExtensionNoAmple.Cover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L, `Stacks.SectionExtensionNoAmple.HasPointwiseNonvanishing` requires that each point lie in the nonvanishing open of some homogeneous section of positive degree.

If X is quasi-compact, L satisfies this condition and a is a homogeneous section of degree `n ≥ 1`, `exists_common_degree_affine_subcover` gives `N ≥ 1` divisible by n, a section of degree N with the same nonvanishing locus as a, and a finite affine cover `V_i` with `V_i ⊆ X_(c_i)` for sections `c_i` of degree N. Refine the pointwise opens to affine opens, extract a finite subcover, and take positive powers to reach a common multiple of the degrees. Neither ampleness nor affineness of `X_(c_i)` itself is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionExtensionNoAmple/Cover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
