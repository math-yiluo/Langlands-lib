# Detection of quasi-coherence on the affine Zariski site

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineOpensQuasiCoherentReflection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, `Scheme.affineOpensModuleRestriction` restricts an 𝒪_X-module to the affine opens endowed with the induced Zariski topology and the restricted structure sheaf. `Scheme.affineOpensModuleRestrictionEquivalence` gives the equivalence of module-sheaf categories from the dense-subsite comparison.

`Scheme.isQuasicoherentOnSite_affineOpensModuleRestriction` preserves quasi-coherence on the site, and `Scheme.isQuasicoherentOnSite_of_affineOpensModuleRestriction` reflects it. `Scheme.isQuasicoherentOnSite_affineOpensModuleRestriction_iff` gives both directions by the quasi-coherence comparison for dense subsites, using that the affine opens form a dense subsite of the site of all opens. The predicate is `IsQuasicoherentOnSite` on both sites; there is no change to the chaotic topology in this comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensQuasiCoherentReflection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.affineZariskiRingedSite_ringSheaf_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
