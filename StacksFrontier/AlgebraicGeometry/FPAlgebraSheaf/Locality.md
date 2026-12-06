# Localizing sections of a quasi-coherent algebra sheaf

Module `StacksFrontier.AlgebraicGeometry.FPAlgebraSheaf.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent algebra sheaf A on a scheme X, an affine open U and a section f ∈ Γ(X, U), `isLocalization_away_sections` shows that the sections of A over the basic open D(f) are the localization of the sections of A over U away from the image of f, the algebra structure being given by restriction. No hypothesis of finite presentation on A is needed.

The proof reads the imported base-change square `AlgebraSheaf.isPushout_sections`, A(D(f)) = A(U) ⊗_{Γ(X, U)} Γ(X, D(f)), as a localization through `Algebra.isLocalization_iff_isPushout`, using that Γ(X, D(f)) is Γ(X, U) localized away from f.

The locality of finite presentation of a quasi-coherent algebra announced in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FPAlgebraSheaf/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.FPAlgebraSheaf.finitePresentation_app_of_span`, `Stacks.FPAlgebraSheaf.isOfFinitePresentation_of_iSup_eq_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
