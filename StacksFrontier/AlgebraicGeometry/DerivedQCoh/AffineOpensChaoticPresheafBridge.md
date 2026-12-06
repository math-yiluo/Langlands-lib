# Passing from the chaotic affine site to module presheaves

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineOpensChaoticPresheafBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On affine opens with the chaotic topology every presheaf satisfies the sheaf condition. `Scheme.affineChaoticSheafPresheafEquivalence` gives the corresponding additive equivalence for modules, and `Scheme.affineChaoticDerivedSheafPresheafEquivalence` gives its derived version. `Scheme.qcohCohomologyProperty_affineChaotic_iff` matches the quasi-coherence conditions on cohomology under this equivalence, so `Scheme.affineChaoticQcohCohomologyEquivalence` restricts it to the associated full subcategories.

`Scheme.quasicoherentDerivedAffineChaoticEquivalenceLocallySmall` transports the comparison from the quasi-coherent derived category on the scheme to the image-class subcategory on the chaotic affine site into the locally small derived-category models.

Finally, a quasi-coherent module on the scheme is cartesian after restriction to the affine site: `Scheme.isIso_canonicalMap_affineChaotic_of_isQuasicoherent` gives invertibility of the affine section base-change comparison. This proves `Scheme.imageOfLE_le_isQuasicoherentOnSite_affineChaotic`, one inclusion from the image of Zariski quasi-coherent modules to intrinsically quasi-coherent modules on the chaotic site.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensChaoticPresheafBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.affineChaoticRingedSite_ringSheaf_eq_ofLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
