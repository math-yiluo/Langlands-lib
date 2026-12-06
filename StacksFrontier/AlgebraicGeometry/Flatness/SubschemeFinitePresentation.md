# Closed subschemes of finite presentation

Module `StacksFrontier.AlgebraicGeometry.Flatness.SubschemeFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file shows that the closed subscheme cut out by a quasi-coherent ideal sheaf `I` on `X` is of finite presentation over `X` exactly when `I` is finitely generated on every affine open.

- `fg_ker_of_finitePresentation`: a surjective ring map of finite presentation has finitely generated kernel.
- `locallyOfFinitePresentation_iff_app`: an affine morphism `f : X ⟶ Y` is locally of finite presentation if and only if its map on sections over every affine open of `Y` is of finite presentation.
- `locallyOfFinitePresentation_subschemeι_iff` and `finitePresentation_subschemeι_iff`: the closed immersion `I.subschemeι` is locally of finite presentation, and also of finite presentation, if and only if the ideal `I(U)` is finitely generated for every affine open `U`.
- `finitePresentation_subschemeι_bot` and `finitePresentation_subschemeι_sup`: the zero ideal sheaf, and the sum of two ideal sheaves with finitely presented subschemes, give finitely presented closed subschemes.

## To watch for

These results are only the affine-local half of Tag 01TV: they concern `I.subschemeι`, not an arbitrary closed immersion, and state finite generation ideal by ideal, not as finite type of the module `I`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/SubschemeFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
