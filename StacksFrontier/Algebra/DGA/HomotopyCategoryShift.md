# The integer shift on the homotopy category of DG modules

Module `StacksFrontier.Algebra.DGA.HomotopyCategoryShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right differential graded modules over a fixed differential graded algebra, `DifferentialGradedModule.Homotopy.add` adds the witnessing degree −1 maps of two homotopies. Thus the homotopy relation respects addition (`homotopyRel_add`), the homotopy category is preadditive (`instPreadditiveHomotopyCategory`), and the quotient functor `toHomotopyCategory` is additive (`instQuotientAdditive`). The category of modules has a zero object (`instHasZeroObject`) because it is preadditive and has all small products, hence a terminal object; its image is a zero object of the homotopy category (`instHasZeroObjectHomotopyCategory`).

`Homotopy.shift` transports a homotopy through an integer shift k by multiplying its underlying map by (−1)ᵏ (`Homotopy.shiftLinearMap`). The differential gets the same sign, so the two signs cancel in the homotopy equation. Therefore the homotopy relation is compatible with the shift (`instIsCompatibleWithShift`), the shift by ℤ descends to the homotopy category (`instHasShiftIntHomotopyCategory`), and the quotient functor commutes with it (`instQuotientCommShift`). `quotientShiftIso M k` is the component at M of that commutation isomorphism, from the class of the shift of M to the shift of the class of M.

The module docstring also announces that the shift functors of the homotopy category are additive and that the shift of the class of a module equals the class of its shift; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DGA/HomotopyCategoryShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 13 are kept. The 5 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.instShiftFunctorHomotopyCategoryAdditive`, `DifferentialGradedModule.quotientShiftIso_hom_eq_eqToHom`, `DifferentialGradedModule.quotientShiftIso_inv_eq_eqToHom`, `DifferentialGradedModule.quotient_map_shiftMap_comp_quotientShiftIso`, `DifferentialGradedModule.quotient_obj_shift`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
