# Relative dualizing complex from a right adjoint

Module `StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ Y whose derived pushforward preserves quasi-coherence of cohomology (the explicit hypothesis `hpush`), assume the induced functor Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y) is a left adjoint; the derived categories are any models `HasDerivedCategory.{w}`. `twistedInverseImage` chooses the right adjoint f^×, and `twistedInverseImageAdjunction` packages Rf_* ⊣ f^×. Given ω_Y^• in D_QCoh(𝒪_Y), `relativeDualizingComplex` defines ω_X^• = f^× ω_Y^•.

`relativeDualizingComplexHomEquiv` gives Hom(K, ω_X^•) ≃ Hom(Rf_* K, ω_Y^•), the inverse of the adjunction's Hom-set equivalence. `relativeDualizingComplexTrace` is the counit at ω_Y^•; `relativeDualizingComplexHomEquiv_apply` expresses the equivalence as pushing a map forward and composing with this trace. The construction assumes the adjoint and does not claim that its value is a dualizing complex for an arbitrary ω_Y^•.

The module docstring also announces the relative dualizing module ω_X, its quasi-coherence, and the description of the inverse equivalence through the unit; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizingModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Duality.isQuasicoherent_relativeDualizingModule`, `Stacks.Duality.relativeDualizingComplexHomEquiv_symm_apply`, `Stacks.Duality.relativeDualizingModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
