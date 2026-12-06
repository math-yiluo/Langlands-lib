# Finite affine covers adjoining a prescribed open

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.AffineCoverOfOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Three facts about a scheme `X`, used in the induction of Stacks Tag 01PF and in applying Tag 01PE (the tags the file cites).

- `exists_finset_affineOpens_sup_eq_top`: if `X` is quasi-compact, then for every open `U` there is a finite set `s` of affine opens with `U ⊔ ⨆ V ∈ s, V = ⊤`. A finite subcover is extracted from the cover of `X` by all its affine opens.
- `isCompact_sup_biSup_affineOpens`: if `U` is quasi-compact, so is `U ⊔ ⨆ V ∈ s, V` for every finite set `s` of affine opens, as a finite union of quasi-compact sets.
- `quasiCompact_opens_ι`: if `X` is quasi-separated and `U` is a quasi-compact open, the inclusion `U.ι` is quasi-compact. A quasi-compact open of a quasi-separated space is retrocompact, so the inclusion is a spectral map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/AffineCoverOfOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
