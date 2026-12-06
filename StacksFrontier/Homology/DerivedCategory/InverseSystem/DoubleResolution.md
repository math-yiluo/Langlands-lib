# Two-term resolutions from short exact sequences

Module `StacksFrontier.Homology.DerivedCategory.InverseSystem.DoubleResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X₁→X₂→X₃ short exact, `shortExactResolutionUnit` augments X₁ in degree zero to the complex X₂→X₃ in degrees zero and one. It is a quasi-isomorphism (`shortExactResolutionUnit_quasiIso`) since degree-zero cohomology is the kernel and degree-one cohomology is zero. Applying an additive functor preserves the degree-zero quasi-isomorphism when the image sequence is exact and its first arrow monic (`map_shortExactResolutionUnit_quasiIsoAt_zero`); it preserves the full quasi-isomorphism when the image sequence is short exact (`map_shortExactResolutionUnit_quasiIso`). Separately, `isoDoubleOfSupport` identifies a ℤ-indexed complex K supported in degrees zero and one with the two-term complex of f : X ⟶ Y, given isomorphisms K⁰ ≅ X and K¹ ≅ Y that carry the differential to f.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/InverseSystem/DoubleResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
