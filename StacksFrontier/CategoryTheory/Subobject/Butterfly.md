# Subobject refinements and common-source quotients

Module `StacksFrontier.CategoryTheory.Subobject.Butterfly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category, `imageSubobject_factors_iff` identifies factoring through the image subobject of f with factoring through f after an epimorphic refinement. Applying this to the map from the biproduct of two subobjects gives `exists_refinement_of_factors_sup`: after refinement, a morphism through their join is a sum of morphisms through the two inclusions.

For a supplied inclusion m : P ⟶ Q over the ambient object, `comp_cokernel_π_eq_zero_iff` identifies vanishing in Q/P with factoring through P. `epi_ofLE_comp_cokernel_π` proves that R ≤ Q maps epimorphically onto Q/P if Q ≤ R ⊔ Y and Y ≤ P, by refinement and cancellation. `exists_iso_cokernel_of_factors_iff` compares two such quotients, possibly of subobjects of different ambient objects, with epimorphic maps out of a common source. If every test map into that source factors into either denominator exactly when it factors into the other, the kernels agree, so the resulting quotients are compatibly isomorphic. This proves the quotient criterion rather than the butterfly isomorphism itself: the butterfly isomorphism and the lattice identities that the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Subobject/Butterfly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 10 are kept. The 8 left out are not needed by the results for which the extract is made: `CategoryTheory.Subobject.arrow_comp_eq_zero_of_le_kernelSubobject`, `CategoryTheory.Subobject.butterfly_denominators_inf_eq`, `CategoryTheory.Subobject.epi_of_comp_arrow_eq`, `CategoryTheory.Subobject.eq_of_isZero_cokernel_ofLE`, `CategoryTheory.Subobject.exists_iso_butterfly`, `CategoryTheory.Subobject.inf_sup_left_inf_inf`, `CategoryTheory.Subobject.inf_sup_right_inf_inf`, `CategoryTheory.Subobject.mk_pullback_arrow_comp`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Subobject.factors_of_epi_comp` is `CategoryTheory.Subobject.stacks_factors_of_epi_comp` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
