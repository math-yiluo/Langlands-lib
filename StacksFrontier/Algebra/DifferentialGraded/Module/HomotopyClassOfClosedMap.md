# Homotopy classes of maps into a shift

Module `StacksFrontier.Algebra.DifferentialGraded.Module.HomotopyClassOfClosedMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG A-modules M and N over a commutative base, `DifferentialGradedModule.homogeneousMapOfHomShift` reads F : M → N[k] as a homogeneous map of degree k from M to N. Its Hom differential is zero (`homogeneousMapDifferential_homogeneousMapOfHomShift`), since F commutes with the shifted differential. `exists_hom_shift_toHomotopyCategory_map_eq` represents every morphism between the corresponding objects of the homotopy category by such an F.

`toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential` says that two representatives with underlying homogeneous maps f and g give the same class exactly when f − g = D(c) for a homogeneous map c of degree k − 1. The proof passes from quotient equality to a null-homotopy of the difference (`homotopic_iff_homotopic_sub_zero`), and then uses the Hom differential characterization.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/HomotopyClassOfClosedMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
