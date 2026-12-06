# Checking that a module sheaf is zero on a cover

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.QuasicoherentComplexDevissage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M on a scheme X, `isZero_schemeModules_iff` says that M is zero exactly when its sections on each open vanish. The forward direction uses evaluation and the reverse compares identity and zero on each open. `isZero_restrict_iff` says that the restriction of M to an open U is zero exactly when `Γ(M, V)` vanishes for every open `V ≤ U`. If the restrictions of M to a family of opens `U i` with `iSup U = ⊤` all vanish, `isZero_schemeModules_of_cover` shows that M is zero: a section restricts to zero on each `V ⊓ U i`, hence is zero by the sheaf property. The family is indexed by any type. The dévissage for natural transformations between triangulated functors on D(QCoh(𝒪_X)) announced by the module docstring is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/QuasicoherentComplexDevissage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 3 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
