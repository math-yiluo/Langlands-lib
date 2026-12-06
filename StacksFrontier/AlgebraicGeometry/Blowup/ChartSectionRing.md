# Section rings and base maps on affine blowup charts

Module `StacksFrontier.AlgebraicGeometry.Blowup.ChartSectionRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent ideal sheaf `ℐ` on a scheme `S`, an affine open `U`, and a section `a` of the ideal over `U`, the corresponding affine blowup chart has section ring `Γ(S, U)[ℐ(U)/a]`. `chartSectionRingIso` identifies the sections over the chart image with this affine blowup algebra, by the restriction isomorphism of the open immersion and the global sections isomorphism for a spectrum. `chartSectionRingIsoBlowup` gives the same identification in the quotient model `Blowup (ℐ.ideal U) a`.

The chart image lies in the inverse image of `U` (`blowUpAffineChart_image_le_preimage`), so the blowup morphism has a map of sections from `Γ(S, U)` to it. The two lemmas `blowUpToBase_appLE_chartSectionRingIso_hom` and `blowUpToBase_appLE_chartSectionRingIsoBlowup_hom` identify this base map with the structure map out of `Γ(S, U)`, so the identifications are of `Γ(S, U)`-algebras. Both rest on two lemmas about an arbitrary open immersion `j : Spec T ⟶ Y`: `SpecMap_appIso_ΓSpecIso_fromSpec` recovers `j` from the identification of the sections over its image with `T`, and `appLE_appIso_ΓSpecIso_of_comp` reads `Spec φ` off a factorization of `j ≫ g` over an affine open, which here is the chart over the base. In particular, `exceptionalChartSection_eq_appLE` identifies the exceptional chart section with the image of `a` from the base.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ChartSectionRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Blowup.SpecMap_chartSectionRingIso_hom_fromSpec`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
