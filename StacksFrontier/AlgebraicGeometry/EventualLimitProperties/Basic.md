# Affineness of projections from cofiltered limits of schemes

Module `StacksFrontier.AlgebraicGeometry.EventualLimitProperties.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemma `isAffine_of_isLimit` proves that the vertex of any limit cone of a diagram of affine schemes is affine, with no cofilteredness condition and with the index category in any universe. The diagram is compared with the diagram obtained by taking global sections and then spectra, through the unit of the Γ–Spec adjunction, which is an isomorphism at each affine stage; Γ and Spec preserve the limit.

For a diagram D indexed by a category I in any universe and an open U of Dᵢ, `preimageDiagram` is indexed by the objects j → i over i and takes the inverse images of U. Its inclusion `preimageDiagramι` into D is componentwise an open immersion (an instance). The cone `preimageCone` has as vertex the inverse image of U in the vertex of a cone c on D, and `preimageConeι` compares it with c restricted over i, through an open immersion. If c is a limit cone and I is cofiltered, `isLimitPreimageCone` shows that the preimage cone is a limit cone: restriction to the over category preserves the limit by initiality, and the relevant squares are pullbacks of open immersions. The lemma `hom_ext_opens` says that morphisms into an open subscheme are determined by their composites with its inclusion.

With affine transition morphisms and U affine, every stage of the preimage diagram is affine (`isAffine_preimageDiagram_obj`). For I cofiltered and c a limit cone, the preimage of an affine open of a stage is then affine (`isAffineOpen_preimage_π_app`), and checking on an affine cover gives `isAffineHom_π_app`: all limit projections are affine morphisms.

The module docstring also announces results on preimage diagrams with affine transition morphisms and on filtered colimits of rings with surjective structure maps; these are not in this file.

References: Tag 01YT.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EventualLimitProperties/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 17 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.EventualLimit.exists_isIso_ι`, `AlgebraicGeometry.EventualLimit.exists_map_eq_zero`, `AlgebraicGeometry.EventualLimit.ker_ι_eq_vanishingIdeal`, `AlgebraicGeometry.EventualLimit.map_arr_eq_zero`, `AlgebraicGeometry.EventualLimit.preimageDiagram_isAffineHom`, `AlgebraicGeometry.EventualLimit.preimageDiagram_isClosedImmersion`, `AlgebraicGeometry.EventualLimit.surjective_ι`, `AlgebraicGeometry.EventualLimit.vanishingIdeal`, `AlgebraicGeometry.EventualLimit.ι_app_arr_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
