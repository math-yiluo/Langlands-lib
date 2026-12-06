# Associativity of relative DG tensor functors on homotopy categories

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssocHomotopy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras A, B, C over a commutative ring R, with carriers and modules in the universe of R, a DG (A,B)-bimodule N and a DG (B,C)-bimodule N′, `DifferentialGraded.Bimodule.tensorHomotopyFunctorAssocIso` identifies tensoring with their composite and tensoring with N followed by N′ as functors from the homotopy category of right DG A-modules to that of right DG C-modules.

First, `assocForward_commShift` shows that the ordinary associativity transformation commutes with integer shifts. This is checked on pure tensors using the sign-free comparison for shifting the module variable. To descend the isomorphism, `assocHomotopyAux` compares the two functors after precomposing with the quotient by homotopy, using the ordinary associativity map, the compatibility of tensoring with the quotient, and functor associators. Both directions then lift through the quotient; their compositions descend from identities.

`tensorHomotopyFunctorAssocIso_hom_app` identifies its component at the class of a module with that of the auxiliary comparison. All pieces of the auxiliary comparison commute with translation, so the descended transformation does too (`tensorHomotopyFunctorAssocIso_commShift`). This is a comparison of homotopy-category functors, not a derived-category associativity result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorAssocHomotopy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
