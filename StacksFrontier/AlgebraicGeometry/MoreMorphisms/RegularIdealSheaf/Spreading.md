# A regular sequence of germs gives a quasi-regular immersion nearby

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.Spreading`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_mem_isQuasiRegularImmersion_of_isRegular_germ`: on a locally Noetherian scheme Z, if the germs at z of a list b of global sections form a regular sequence in the local ring, then on some open V ∋ z the zero scheme of b is a quasi-regular immersion into V (the implication (1) → (12) of Tag 063I for this ideal sheaf). `statement063I` packages it as a proof of `Statement063I`.

The regular germs are weakly regular, hence quasi-regular (`isQuasiRegular_of_isWeaklyRegular`, a list form of the ring lemma); only weak regularity is used. The local ring is the localization of the Noetherian ring of sections of an affine open W ∋ z at the prime of z, so Tag 061Q gives a section g invertible at z with the restrictions of b quasi-regular over Γ(D(g)). The affine zero-scheme criterion `isQuasiRegularImmersion_comap_ofIdealTop_of_isQuasiRegular` then applies with V = D(g).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularIdealSheaf/Spreading.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
