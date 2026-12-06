# Comparing the affine Zariski and chaotic derived categories

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineOpensChaoticComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine open U of a scheme X, `Scheme.affineOpensModuleCohomologyIso` identifies the cohomology over U of a sheaf of 𝒪ₓ-modules with the cohomology over U, on the affine Zariski site, of its restriction to the affine opens; restriction is an equivalence of module categories. With Serre vanishing on affine opens this gives `Scheme.isZero_moduleCohomology_affineZariskiRingedSite`: positive-degree cohomology of a quasi-coherent module on the affine site vanishes over every object. `Scheme.isQuasicoherentOnSite_affineZariski_iff` compares quasi-coherence on this site with that of the corresponding module on the scheme, and the instance `Scheme.isWeakSerreClass_isQuasicoherentOnSite_affineZariski` transports the weak Serre class property. No hypothesis on X is needed.

With the derived categories in the standard model, on the same affine category with the chaotic topology, `Scheme.affineOpensChaoticQuasicoherentDerivedCategory` uses the image class of Zariski quasi-coherent modules as its cohomology condition. `Scheme.affineOpensChaoticDerivedEquivalence` compares this category with the quasi-coherent derived category on the affine Zariski site by change of topology; the affine module cohomology vanishing supplies its acyclicity hypothesis. `Scheme.quasicoherentDerivedAffineChaoticEquivalenceOfIsQuasicoherent` composes with derived restriction to affine opens to obtain the corresponding equivalence from the scheme. This is the comparison through the image-class version of the chaotic site, not its identification with the intrinsic quasi-coherence condition there.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensChaoticComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.quasicoherentDerivedAffineChaoticEquivalence`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
