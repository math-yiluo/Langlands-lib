# Transport of a closed subscheme inclusion

Module `StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafEqToHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An equality of ideal sheaf data induces an equality of the closed subschemes they cut out.

For `I J : X.IdealSheafData` and `h : I = J`, `eqToHom_subscheme_comp_subschemeι` says that the transport map from `I.subscheme` to `J.subscheme` followed by `J.subschemeι` equals `I.subschemeι`. The proof reduces to reflexivity by cases on `h`. The lemma is registered for reassociated compositions.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/IdealSheafEqToHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
