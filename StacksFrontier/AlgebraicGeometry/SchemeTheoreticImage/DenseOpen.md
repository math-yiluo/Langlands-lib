# An open subscheme inside its scheme-theoretic closure

Module `StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.DenseOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open V of a scheme X, the scheme-theoretic image of the inclusion of V restricts over V to an isomorphism (`Stacks.SchemeTheoreticImage.isIso_imageι_restrict`). The file constructs the map `toPreimage` from V to the preimage of V in the image, shows it is a section of that restriction, and proves it is an isomorphism (`isIso_toPreimage`).

For an open U, `isSchemeTheoreticallyDominant_of_dense` says that scheme-theoretic density of U implies that its inclusion is scheme-theoretically dominant, and `isSchemeTheoreticallyDense_of_dominant` gives the converse when the inclusion is quasi-compact. If the inclusion of V is quasi-compact, `isSchemeTheoreticallyDense_preimage_imageι` shows the preimage is scheme-theoretically dense in the image: the factor through the image is scheme-theoretically dominant and quasi-compact, and the converse above applies. `isSchemeTheoreticallyDense_preimage_subschemeι` and `isSchemeTheoreticallyDominant_toSubscheme` give the same for the closed subscheme of an ideal sheaf I with I = ker of the inclusion of V, through the map `toSubscheme`.

The last comparison, `exists_iso_of_isSchemeTheoreticallyDense`, treats two closed immersions after identifying the ambient schemes and supplying maps identifying their specified open pieces. Scheme-theoretic dominance of the open into the first closed subscheme identifies its defining kernel with the kernel of the open map. The other closed immersion is cut out by that same kernel, so there is an isomorphism of the closed subschemes compatible with the immersions. The theorem takes the exact maps and compatibility equations needed for this comparison as hypotheses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SchemeTheoreticImage/DenseOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
