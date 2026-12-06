# A uniform upper bound for derived direct image

Module `StacksFrontier.AlgebraicGeometry.TotalDirectImage.BoundedCohomologicalDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact quasi-separated morphism f : X → S with quasi-compact target, there is one integer N such that Hᵐ(Rf_*E) vanishes for m ≥ N whenever E, an object of the unbounded derived category of 𝒪_X-modules, has quasi-coherent cohomology and no positive cohomology (`exists_isZero_homology_derivedPushforward_of_isLE_zero`). The bound depends on the morphism rather than on E.

`isZero_homology_derivedPushforward_of_isBasis` holds for an arbitrary morphism f: if B is a basis of the opens of S and, for every V ∈ B, the right derived functors of sections over f⁻¹V vanish on quasi-coherent modules from degree N on, then Hᵐ(Rf_*E) = 0 for m ≥ b + N whenever E has quasi-coherent cohomology and lives in degrees ≤ b. The derived sections estimate gives vanishing of the cohomology presheaf of Rf_*E on the opens of B; the cohomology sheaf is the sheafification of that presheaf, so it vanishes. The main theorem is the case b = 0, with the basis and bound given by `exists_isBasis_isZero_rightDerivedPlus_sectionsOnPreimage` from another file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08D5](https://stacks.math.columbia.edu/tag/08D5) | `exists_isZero_homology_derivedPushforward_of_isLE_zero` | bounded_cohomological_dimension |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TotalDirectImage/BoundedCohomologicalDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
