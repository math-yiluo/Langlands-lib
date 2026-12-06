# Rescaling all arguments of a homogeneous polynomial

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.HomogeneousRescale`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homogeneous multivariate polynomial φ of degree d and a coefficient homomorphism into a commutative semiring, `stacks_eval₂_const_mul` shows that multiplying every argument by the same scalar u multiplies the value by uᵈ. The scalar need not be a unit. The proof expands the evaluation into monomials, each of whose exponent sums is d. `stacks_eval₂Hom_const_mul` restates the result for the evaluation homomorphism. This is the rescaling calculation used in Tag 01N8.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/HomogeneousRescale.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `MvPolynomial.IsHomogeneous.eval₂Hom_const_mul` is `MvPolynomial.IsHomogeneous.stacks_eval₂Hom_const_mul` here; `MvPolynomial.IsHomogeneous.eval₂_const_mul` is `MvPolynomial.IsHomogeneous.stacks_eval₂_const_mul` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
