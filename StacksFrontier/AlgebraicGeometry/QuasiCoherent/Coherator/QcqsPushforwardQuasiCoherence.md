# Quasi-coherent cohomology under derived pushforward

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.QcqsPushforwardQuasiCoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ Y` quasi-compact and quasi-separated, `derivedCategoryBPlus_derivedPushforward_singleFunctor_obj` shows that `Rf_*` of a quasi-coherent module placed in degree zero lies in `D⁺_QCoh(𝒪_Y)`: it is bounded below, and its cohomology sheaves are quasi-coherent because the higher direct images of a quasi-coherent module are (Tag 01XJ). `derivedCategoryBPlus_derivedPushforward_obj_of_isGE` extends this to bounded below objects with quasi-coherent cohomology, since `Rf_*` is triangulated, preserves lower bounds, and the quasi-coherent modules form a weak Serre subcategory; no hypothesis on `Y` is needed.

If `Y` is also quasi-compact, `isQuasicoherent_homologyFunctor_derivedPushforward` (part (1) of Tag 08D5) gives quasi-coherent `Hⁱ(Rf_*E)` for every `E` with quasi-coherent cohomology. For fixed `i`, the uniform truncation comparison `exists_isIso_homologyFunctor_map_derivedPushforward_truncGEπ` computes this cohomology from `τ_{≥ i-N}E`, which is bounded below and still has quasi-coherent cohomology. Quasi-compactness of `Y` enters only through that uniform `N`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/QcqsPushforwardQuasiCoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
