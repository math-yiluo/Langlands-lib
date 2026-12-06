# Changing generators in quadratic relations

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.ChangeOfGenerators`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a generating family of the maximal ideal of a local ring, `exists_cubicExpansion_of_coeffs_mem` writes a quadratic expression with all coefficients in the maximal ideal as a cubic expression. `exists_quadraticRelation_sub` therefore replaces quadratic coefficients by congruent ones modulo the maximal ideal without changing the existence of a cubic relation. `exists_quadraticRelation_changeOfGenerators` transports such a relation by substitution expressing each old generator in terms of the new ones; the cubic expansion can be recovered from membership in the cube of their common ideal.

A lift of an invertible residue matrix has unit determinant by `isUnit_det_of_residue_det_ne_zero`, and preserves the generated ideal by `span_range_eq_of_isUnit_det`. `exists_det_ne_zero_annihilating` chooses a change of coordinates moving a nonzero residue linear form in three variables onto its last coordinate. `exists_span_eq_and_sq_eq_cubicExpansion` uses this, the transport of the relation and `exists_sq_eq_cubicExpansion` (a relation whose `(3, 3)` coefficient is a unit and whose other coefficients lie in `𝔪` gives `x₃² = Σ bᵢⱼₖ xᵢxⱼxₖ`) to turn a relation whose residue coefficient matrix is `c · lᵢlⱼ`, with `c ≠ 0` and `l ≠ 0`, into `x'₃² = Σ b'ᵢⱼₖ x'ᵢx'ⱼx'ₖ` for a new generating triple `x'`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/ChangeOfGenerators.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
