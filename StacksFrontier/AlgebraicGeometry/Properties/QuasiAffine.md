# Detecting affine isomorphisms on global sections

Module `StacksFrontier.AlgebraicGeometry.Properties.QuasiAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isIso_of_isAffine_of_isIso_appTop` proves that a morphism between affine schemes is an isomorphism if the induced map of rings of global sections is an isomorphism. Under the canonical identifications of each affine scheme with the spectrum of its sections, the morphism is the spectrum of that ring map.

The module docstring describes results on the canonical morphism to the spectrum of global sections and on open immersions of quasi-affine schemes; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/QuasiAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.image_basicOpen_appTop_of_le_opensRange`, `AlgebraicGeometry.isIso_morphismRestrict_of_isAffine`, `AlgebraicGeometry.isIso_toSpecΓ_restrict_basicOpen`, `AlgebraicGeometry.isPullback_id_toSpecΓ_of_isOpenImmersion`, `AlgebraicGeometry.opensRange_basicOpen_ι_comp_toSpecΓ`, `AlgebraicGeometry.opensRange_eq_of_isIso_morphismRestrict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
