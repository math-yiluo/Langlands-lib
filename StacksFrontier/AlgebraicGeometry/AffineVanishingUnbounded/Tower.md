# Global sections of the sheafified map to a truncation

Module `StacksFrontier.AlgebraicGeometry.AffineVanishingUnbounded.Tower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integer-indexed complex `M` of modules over a commutative ring `R`, let `π : M ⟶ τ≥m M` be the canonical map to its truncation. The theorem `quasiIsoAt_globalSectionsOver_map_tilde_map_πTruncGE` applies termwise associated sheaf on `Spec R` and then termwise global sections to `π`, and proves that the resulting map is a quasi-isomorphism in every degree `r ≥ m`.

The natural isomorphism between the identity and the composite of the two termwise functors identifies the map with `π` itself. Thus the degreewise assertion is the usual one for the algebraic truncation. The theorem concerns ordinary global sections of the truncation map, not a limit of the tower or preservation of such a limit by derived global sections. The limit argument and the other main results announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineVanishingUnbounded/Tower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isIso_globalSectionsComplexComparison_of_isDerivedLimit`, `AlgebraicGeometry.isIso_globalSectionsComplexComparison_tilde_of_isDerivedLimit`, `AlgebraicGeometry.isIso_homologyFunctor_map_comparison_comp_derivedGlobalSectionsOver_map`, `AlgebraicGeometry.isZero_homologyFunctor_derivedGlobalSectionsOver_of_isStrictlyGE`, `AlgebraicGeometry.quasiIso_globalSectionsOver_map_of_tilde_truncGE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
