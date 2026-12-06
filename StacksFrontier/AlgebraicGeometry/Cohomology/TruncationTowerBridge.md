# Presenting a quasi-coherent complex by its derived truncation limit

Module `StacksFrontier.AlgebraicGeometry.Cohomology.TruncationTowerBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `E` be an object of the derived category of `𝒪_X`-modules on a scheme `X` (locally small model) with quasi-coherent cohomology sheaves. If the product of its tower `τ_{≥ -n}E` exists, `exists_isDerivedLimit_truncGETower_of_isQuasicoherent` (Tag 08D3 in canonical form) exhibits a distinguished triangle `E ⟶ ∏ τ_{≥ -n}E ⟶ ∏ τ_{≥ -n}E ⟶ E⟦1⟧`. The first arrow has the canonical truncation maps as components. The second is the Milnor difference map, whose components subtract the next projection followed by the tower transition from the current projection.

The product gives some presented derived limit `L`. Compatibility of the truncation maps with the transitions makes their product map kill the difference map, so exactness of the triangle gives a factorization `c : E ⟶ L`. The theorem `isIso_to_isDerivedLimit_truncGETower_of_isQuasicoherent` makes `c` invertible, and the triangle of `L` is transported along it.

The module docstring also announces the transport of a derived limit of a tower along objectwise isomorphisms, quasi-coherence of the cohomology of a complex of quasi-coherent modules, and invertibility of the global-sections comparison for a complex of `tilde` modules given a resolution tower; none of them is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/TruncationTowerBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isIso_globalSectionsComplexComparison_tilde_of_resolutionTower`, `Stacks.DerivedLimit.exists_distTriang_of_towerIso`, `Stacks.TruncationTower.isQuasicoherent_homologyFunctor_Q_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
