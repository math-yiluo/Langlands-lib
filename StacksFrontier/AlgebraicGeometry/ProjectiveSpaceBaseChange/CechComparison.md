# Base change of Čech complexes for finite affine covers

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.CechComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cartesian square with affine bases S and T, let F be quasi-coherent on the original scheme X and choose a finite open cover of X with every nonempty-indexed finite intersection affine. The isomorphism `cechBaseChangeIso` identifies the Čech complex after scalar extension along the ring map on global functions of S and T with the Čech complex of the pulled-back module and preimage cover.

The comparison uses base change of sections on each affine intersection. It commutes with restriction, hence with the alternating Čech differential. The finite products in each degree are preserved by the additive scalar change functors. The complex-level isomorphism needs no flatness; the separate result `preservesHomology_baseChange` uses flatness of the ring map to give preservation of homology, and `flat_appLE_Spec_map` shows that for `Spec.map φ` this ring map is flat when `φ` is.

`cechBaseChangeIsoOfPreimage` is the same isomorphism for a second cover of the upper scheme that agrees memberwise with the preimage cover. The module docstring also announces the special case of the standard charts of projective space; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceBaseChange/CechComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 18 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SectionsBaseChange.comparisonDeg_hom_tmul`, `Stacks.AlgebraicGeometry.SectionsBaseChange.degreewiseIso_hom_tmul`, `Stacks.ProjectiveCohomology.cechBaseChangeIsoChart`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
