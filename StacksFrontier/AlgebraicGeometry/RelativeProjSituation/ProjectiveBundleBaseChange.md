# Projective bundles under pullback

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.ProjectiveBundleBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : X → Y` and let `ℰ` on Y and `ℰ′` on X be quasi-coherent modules, together with an isomorphism `ℰ′ ≅ g^*ℰ`. The comparison `projectiveBundleBaseChange` is a map `P(ℰ′) → P(ℰ)`. With the bundle projections and g it gives a Cartesian square by `isPullback_projectiveBundleBaseChange`. The lemma `isPullback_projectiveBundleToBase_baseChange` is the same square with the projection to X as the first leg.

The symmetric power pullback isomorphisms preserve graded multiplication and the unit, giving `symmetricSituationPullbackHom`, an isomorphism in each degree. Applying relative Proj base change to this homomorphism proves the square. The projective bundles here are relative Proj of the symmetric algebras of quasi-coherent modules; neither local freeness nor finite rank is assumed. The module docstring also announces comparison isomorphisms with the two fibre products and their projection equations; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/ProjectiveBundleBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 5 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.projectiveBundleBaseChangeIso`, `Stacks.RelativeProj.projectiveBundleBaseChangeIsoFlip`, `Stacks.RelativeProj.projectiveBundleBaseChangeIsoFlip_hom_fst`, `Stacks.RelativeProj.projectiveBundleBaseChangeIsoFlip_hom_snd`, `Stacks.RelativeProj.projectiveBundleBaseChangeIsoFlip_hom_snd_comp_projectiveBundleToBase`, `Stacks.RelativeProj.projectiveBundleBaseChangeIso_hom_fst`, `Stacks.RelativeProj.projectiveBundleBaseChangeIso_hom_snd`, `Stacks.RelativeProj.projectiveBundleBaseChange_comp_projectiveBundleToBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
