# Associator and unitor equations for a transported tensor

Module `StacksFrontier.CategoryTheory.Monoidal.ReseatConstraints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `e : curriedTensor C ≅ T` and `ε : 𝟙_ C ≅ U`, `CategoryTheory.MonoidalCategory.reseat_associator_whisker` writes the associator of `reseat e ε` as the original associator conjugated by `reseatIso` and its whiskerings. `reseat_rightUnitor` and `reseat_leftUnitor` write the unitors as `(reseatIso e X U).inv ≫ X ◁ ε.inv ≫ (ρ_ X).hom` and `(reseatIso e U X).inv ≫ ε.inv ▷ X ≫ (λ_ X).hom`; no braiding is assumed.

`reseat_associator_comp` transports an associativity equation for comparison maps m, n, p, q out of tensor products for T: if it holds for the original structure after each comparison is precomposed with `reseatIso`, it holds for `reseat e ε`. The proof substitutes the formulas for the associator and the whiskerings and cancels the common prefix. `reseat_associator_comp_of_eq` takes the four precomposites as separate equations. `reseat_rightUnitor_comp` and `reseat_leftUnitor_comp` do the same for unit equations, with `_of_eq` variants and `_of_unitality` variants whose hypothesis writes the original unitor through the comparison, with `ε.hom` in place of `ε.inv`.

The module docstring also announces formulas for the transported braiding and symmetry, their transport lemmas, a formula for the inverse right unitor and one for the left unitor through the braiding; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Monoidal/ReseatConstraints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 11 are kept. The 8 left out are not needed by the results for which the extract is made: `CategoryTheory.MonoidalCategory.reseatSymmetric_braiding`, `CategoryTheory.MonoidalCategory.reseatSymmetric_braiding_comp`, `CategoryTheory.MonoidalCategory.reseatSymmetric_braiding_comp_of_eq`, `CategoryTheory.MonoidalCategory.reseat_braiding`, `CategoryTheory.MonoidalCategory.reseat_braiding_aux`, `CategoryTheory.MonoidalCategory.reseat_braiding_comp`, `CategoryTheory.MonoidalCategory.reseat_leftUnitor_via_braiding`, `CategoryTheory.MonoidalCategory.reseat_rightUnitor_inv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
