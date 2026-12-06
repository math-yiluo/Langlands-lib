# Trivialization by a nonvanishing section

Module `StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L` be an invertible sheaf of modules on a ringed space whose stalks are all local rings, and `s` a global section. `bijective_smul_eval_of_le_nonvanishingOpen` says that on every open `V` contained in the nonvanishing open, `c ↦ c • s|_V` is a bijection from `𝒪_X(V)` to `L(V)`. On stalks, the map `𝒪_X → L` determined by `s` sends the germ of `α` to `germ α • germ s` (`stalkMapL_unitHomEquiv_symm_grpGerm`). A tensor inverse makes the stalk an invertible module over the local ring, and an element of it outside `𝔪 · L_y` is a basis, so on the nonvanishing locus the stalk map is bijective (`bijective_stalkMapL_unitHomEquiv_symm`). The stalk criterion gives bijectivity on sections. `isIso_of_isIso_val_app` separately assembles isomorphisms on all section objects of a sheaf-module map. Invertible modules are quasi-coherent by the finite locally free rank-one criterion, including the scheme form `Scheme.isQuasicoherent_of_isInvertible`. The isomorphism `𝒪_X ⟶ L` over the nonvanishing open (the trivialization clause of Tag 01CY) announced in the module docstring is not in the file; only its sectionwise form above is.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingTrivialization/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Scheme.isIso_over_nonvanishingOpen`, `Stacks.SheafOfModules.grpGerm_res`, `Stacks.SheafOfModules.isIso_over_nonvanishingOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
