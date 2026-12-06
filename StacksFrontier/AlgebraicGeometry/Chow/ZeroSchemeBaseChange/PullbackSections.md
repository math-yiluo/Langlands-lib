# Global sections and the pullback adjunction unit

Module `StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ Y` and a module sheaf F on Y, `AlgebraicGeometry.pullbackGlobalSections_eq_unit` identifies the canonical map `Γ(Y, F) → Γ(X, f^*F)` with the component of the adjunction unit on the top open, since restriction along `f⁻¹(Y) = X` is the identity. For `g : Y ⟶ Z` and a module sheaf L on Z, `pullbackGlobalSections_injective_pullbackComp` proves that the comparison `f^*g^*L ≅ (f ≫ g)^*L` is injective on global sections: the component of its inverse on global sections is a left inverse. The injective map here is the comparison of iterated pullbacks, not the map `Γ(Y, F) → Γ(X, f^*F)` for an arbitrary f. The module docstring also announces that the pullback map on global sections is functorial in the morphism; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ZeroSchemeBaseChange/PullbackSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.pullbackGlobalSections_comp_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
