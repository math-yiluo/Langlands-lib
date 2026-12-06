# Comparing two presentations of relative Proj

Module `StacksFrontier.AlgebraicGeometry.ProjPresentationCompare.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose two presentations of relative Proj over `S`, one from a `GradedAlgebra` and the other from `Stacks.RelativeProj.Data`, have inverse graded ring homomorphisms on each affine open. Assume the forward maps commute with restrictions and identify the degree-zero maps from the base functions. Then `exists_iso_relativeProj` gives an isomorphism of the two relative Proj schemes compatible with their structure maps to `S`.

The inverse graded maps also commute with restriction and respect the base maps (`res_comp_hn`, `base_comp_hn`). The inverse identities give the irrelevant-ideal inclusions needed for everywhere-defined maps of Proj, and `projIso` is the chart isomorphism `𝒞.projOver U ≅ Proj (ℬ U)`, whose forward map is `Proj.map` of the inverse homomorphism, `Proj.map` being contravariant. Its base and transition identities let `chartFamily` transport the pullback charts and their gluing. The resulting comparison is over the base, not merely an isomorphism of the underlying schemes.

Alternatively, `exists_iso_relativeProj_of_inverse` replaces the inverse graded homomorphisms by two-sided functional inverses that preserve degrees. It still assumes restriction and base compatibility of the forward maps. The construction `gradedRingHomInverse` derives the inverse homomorphism laws by applying the forward homomorphism and using the two inverse identities.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjPresentationCompare/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
