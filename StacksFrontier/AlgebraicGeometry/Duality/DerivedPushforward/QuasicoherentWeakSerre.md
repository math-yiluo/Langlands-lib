# Quasi-coherent modules form a weak Serre subcategory

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.QuasicoherentWeakSerre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme X, `isQuasicoherent_X₂_of_shortExact` proves that a short exact sequence of 𝒪_X-modules with quasi-coherent outer terms has quasi-coherent middle term. Restrict to affine opens by exact restriction and apply `isQuasicoherent_X₂_of_shortExact_of_isoSpec`, which transports the spectrum case along a scheme isomorphism. Quasi-coherence is detected on the affine opens.

Together with zero and closure under kernels, cokernels, and isomorphisms, extension closure gives `isQuasicoherent_isWeakSerreClass`. `isQuasicoherent_isWeakSerre` gives the five-term exact-sequence version, in which quasi-coherence of the four outer terms implies it for the middle term. `derivedQuasicoherent_isTriangulated` makes the full subcategory of complexes with quasi-coherent cohomology triangulated, in the locally small model of D(𝒪_X). This is a result about a subcategory of the derived category of all module sheaves, not an identification with the derived category of quasi-coherent sheaves.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/QuasicoherentWeakSerre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
