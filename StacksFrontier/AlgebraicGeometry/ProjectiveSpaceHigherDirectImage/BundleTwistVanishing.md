# Degree-one generators of graded section algebras

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.BundleTwistVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`span_range_eq_top_of_semilinear_surjective` transfers a spanning family along a surjection of modules preserving zero and addition and satisfying `f(rx) = σ(r)f(x)`. It needs only a function `σ` on scalars with this action identity, not a specified ring homomorphism. Span induction on a preimage under f proves the assertion.

For a graded algebra over a scheme, suppose its section ring on an open V is generated over degree zero by its degree-one part. Then `exists_degreeOne_generators_of_span` turns a family spanning the degree-one sections over `Γ(V, 𝒪_S)` into an algebra generating family indexed by the same set. The subalgebra contains the span because multiplication by the image of a base scalar acts as scalar multiplication.

For a quasi-coherent module `ℰ`, with quasi-coherence of the symmetric algebra pieces supplied, `exists_span_sectionPieces_one` takes a spanning family of `Γ(V, ℰ)` on an affine open V to a spanning family of the degree-one sheafified symmetric algebra sections. It first uses surjectivity onto `Sym¹` and then the affine sheafification comparison. The module docstring announces the vanishing of the higher direct images of the twists on a projective bundle outside the degrees 0 to n; that result and its intermediate steps are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/BundleTwistVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 3 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.exists_span_sections`, `Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.image_inf_of_isOpenImmersion`, `Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.inf_basicOpen_eq_basicOpen_prod`, `Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.isBasis_trivializing`, `Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.isZero_rightDerivedPlus_pushforward_piece`, `Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.isZero_rightDerivedPlus_pushforward_piece_of_span`, `Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.isZero_rightDerivedPlus_pushforward_twist`, `Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.restrictIsoFreeOfLE`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
