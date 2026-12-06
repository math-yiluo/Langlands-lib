# Transport of an ideal along a ring isomorphism

Module `StacksFrontier.AlgebraicGeometry.Blowup.TwoGeneratorQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an isomorphism `e : A ≅ B` of commutative rings and an ideal J of B, `AlgebraicGeometry.Ideal.comap_hom_eq_map_inv` says that taking the inverse image of J along `e.hom` is the same as taking its image along `e.inv`. The proof uses the corresponding equality for the induced ring equivalence.

The module docstring also announces that `Spec (A ⧸ I) ⟶ Spec A` is, as an arrow, the closed subscheme cut out by I, the computation of the kernel of the map on global sections, and the identification of the centre of the two-generator square; those results are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/TwoGeneratorQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.arrowIsoKerSubschemeι`, `AlgebraicGeometry.Spec.arrowIsoQuotientSubschemeι`, `AlgebraicGeometry.ker_Spec_map_quotient_mk`, `AlgebraicGeometry.ker_appTop_Spec_map`, `Stacks.AlmostBlowUp.twoGenerator_center`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
