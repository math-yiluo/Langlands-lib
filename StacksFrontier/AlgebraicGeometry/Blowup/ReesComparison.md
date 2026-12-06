# Comparing two constructions of the blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

There are two constructions of the blowup in an ideal sheaf `I`: relative Proj of the graded Rees sheaf (`AlgebraicGeometry.blowUp`), and gluing projective spectra of ordinary Rees algebras on affine opens (`Stacks.Blowup.blowUp`). Over an affine open `U` the degree-`n` homogeneous sections on the sheaf side are identified with I(U)ⁿ (`reesPieceEquiv`), using only the fields of the chosen `ReesAlgebraData`. Sending a corresponding coefficient `a` to the monomial a·tⁿ then identifies this piece with the ordinary Rees piece (`reesGradedPieceEquiv`).

The degreewise maps assemble to a ring isomorphism `reesSectionRingEquiv` by direct sums, which preserves degrees in both directions (`reesSectionGradedHom`, `reesSectionGradedHomInv`). Its inverse decomposes a polynomial by degree and applies the inverse identification on each component. Multiplicativity follows from multiplication of coefficients and addition of degrees. The comparison commutes with restriction between affine opens (`reesSectionGradedHom_comp_gradedSectionRestriction`) and on the base ring sends functions to constant polynomials (`sectionRingZeroMap_comp_reesSectionGradedHom`).

The resulting isomorphism `reesDataIso` of relative Proj gluing data gives the isomorphism `AlgebraicGeometry.blowUpIso` of the two blowups. `blowUpIso_hom_blowUpToBase` shows that it is an isomorphism **over the base scheme**, not just an isomorphism of the underlying schemes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 35 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.gradedOne_eq`, `AlgebraicGeometry.reesSectionRingEquiv_apply`, `AlgebraicGeometry.reesSectionRingEquiv_symm_apply`, `AlgebraicGeometry.relativeProjChart_blowUpIso_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
