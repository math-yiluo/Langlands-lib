# The structure sheaf in the right slot of tensor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.UnitRightFactorCollapse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with `AddCommGrpCat` sheafification and `WEqualsLocallyBijective`, with the sheaf tensor additive in each variable and the total complexes existing, the isomorphism `structureSheafComplexTensorRightIso` identifies Tot(A ⊗ O[0]) with A: it is the right unitor `ρ_ A` of the monoidal structure on cochain complexes. By `rightUnitor_inv_f`, its inverse in degree t is the right unitor of Aᵗ followed by the inclusion of the (t, 0) summand. With `sheafRightUnitor_inv_val_app`, `rightUnitor_inv_f_val_app` shows that the inverse carries a local section a to a ⊗ 1, and `rightUnitor_hom_f_val_app_one` sends this tensor back to a. There is no sign in these formulas.

The module docstring also announces the formula a ⊗ k ↦ k • a for every scalar section k; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/UnitRightFactorCollapse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.rightUnitor_hom_f_val_app`, `AlgebraicGeometry.RingedSite.structureSheafComplexTensorRightIso_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
