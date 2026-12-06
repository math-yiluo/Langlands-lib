# Reducing preservation of top-degree vanishing to affine base change

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.VanishingLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isZero_rightDerivedPlus_pushforward_of_affineCase`: in a top-degree base-change situation, the higher direct images along the base-changed morphism f' of every quasi-coherent module vanish in degrees above d, granted the hypothesis that for every cartesian square with both bases affine and quasi-compact quasi-separated f, vanishing above d for f implies vanishing above d for the base-changed morphism. The affine-square case is thus an explicit hypothesis.

The proof is local on the new target. Each point has an affine open neighbourhood mapping into an affine open of the original target; restricting the square to these opens gives a cartesian square, and the standing vanishing survives restriction on the original target. The hypothesis gives vanishing on each open of this cover, and compatibility of higher direct images with restriction (Tag 01E5) and `isZero_of_isZero_restrict_cover` (a module whose restrictions to the members of an open cover vanish is zero, by comparing stalks) yield global vanishing.

`isZero_of_isZero_sections_of_isAffine`: a quasi-coherent module on an affine scheme with zero global sections is zero. The proof transports the module to `Spec Γ(T, ⊤)` along `isoSpec`, where quasi-coherence makes it the tilde of its zero module of global sections. The module docstring also lists two statements about the vanishing of `H⁰`, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/VanishingLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_cohomology_zero_of_isAffine`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_sections_of_isZero_cohomology_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
