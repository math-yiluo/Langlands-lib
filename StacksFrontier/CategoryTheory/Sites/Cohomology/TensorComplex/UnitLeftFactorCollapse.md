# The structure sheaf in the left slot of tensor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.UnitLeftFactorCollapse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with `AddCommGrpCat` sheafification and `WEqualsLocallyBijective`, with the sheaf tensor additive in each variable and the total complexes existing, the isomorphism `structureSheafComplexTensorLeftIso` identifies Tot(O[0] ⊗ B) with B: it is the left unitor `λ_ B` of the monoidal structure on cochain complexes, whose source is Tot(O[0] ⊗ B) by definition. By `leftUnitor_inv_f`, its inverse in degree r is the left unitor of Bʳ followed by the inclusion of the (0, r) summand. With `sheafLeftUnitor_inv_val_app`, the inverse left unitor of sheaves of modules on local sections, this gives `leftUnitor_inv_f_val_app`: on degree-r sections the inverse sends b to 1 ⊗ b. Then `leftUnitor_hom_f_val_app_one` says that the forward unitor sends this pure tensor back to b.

The module docstring also announces the forward formula r ⊗ b ↦ r • b for every scalar section and two identifications of spellings; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/UnitLeftFactorCollapse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.leftUnitor_hom_f_val_app`, `AlgebraicGeometry.RingedSite.structureSheafComplexTensorLeftIso_eq`, `AlgebraicGeometry.RingedSite.tensorComplex_obj_obj_eq_tensorObj`, `AlgebraicGeometry.RingedSite.tensorUnit_eq_structureSheafComplex`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
