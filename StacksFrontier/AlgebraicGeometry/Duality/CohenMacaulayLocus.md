# Stalkwise concentration of a dualizing complex and the Cohen–Macaulay condition

Module `StacksFrontier.AlgebraicGeometry.Duality.CohenMacaulayLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A Noetherian local ring with a dualizing complex is Cohen–Macaulay exactly when the complex is concentrated in one cohomological degree. The theorem `isCohenMacaulayLocalRing_iff_concentrated` reduces to a normalized dualizing complex, since concentration is invariant under shifts. Localization preserves dualizing complexes and commutes with cohomology, so `isCohenMacaulayLocalRing_localization_iff` gives the criterion for A_𝔭 with A Noetherian: all but one Hⁱ(ω)_𝔭 vanish. For a dualizing complex K on a locally Noetherian scheme X, in any model of D(𝒪_X), affine dualizing models then give `isCohenMacaulayLocalRing_stalk_iff_stalkwise`: 𝒪_{X,x} is Cohen–Macaulay exactly when all but one cohomology sheaf of K has zero stalk at x.

For a connected locally Noetherian Cohen–Macaulay scheme, the degree of concentration is locally constant. On an affine chart only finitely many cohomology modules of the model are nonzero, each finite with closed support, so the vanishing of the other localized modules persists on a neighbourhood. The degree is unique since the localized dualizing complex is not zero. Connectedness gives one degree everywhere; hence `exists_coherent_iso_single_of_connected` gives n with Hⁿ(K) coherent and K ≅ Hⁿ(K)[−n]. That Hⁿ(K) is Cohen–Macaulay is not part of this statement; it is `exists_coherent_cohenMacaulay_iso_single_of_connected` in `StacksFrontier/AlgebraicGeometry/Duality/CohenMacaulayDualizingModule.lean`.

The module docstring also lists the openness of the Cohen–Macaulay locus, the Cohen–Macaulayness of that locus, the derived-stalk form of clause (2) and clause (1) of Tag 0AWT; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CohenMacaulayLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 23 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
