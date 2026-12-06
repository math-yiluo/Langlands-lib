# Vanishing of positive-degree cohomology of nonnegative twists

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.CoherentSerreVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On the polynomial Proj model of projective n-space over a commutative ring R, `isZero_Hgroup_twistingSheaf_of_pos` proves Hᵐ(𝒪(e))=0 for e≥0 and m>0. It uses the computed twist cohomology, whose potentially nonzero cases are degree zero and a top-degree range with negative twist, and transfers zero across the comparison with sheaf cohomology.

The file also gives degree-one generation of the polynomial grading and deduces invertibility of 𝒪(1). The module docstring also announces the presentation of a coherent sheaf as a quotient of twists, finiteness of its cohomology over a Noetherian R and the vanishing of the higher cohomology of its high twists; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/CoherentSerreVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 5 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.SerreVanishing.exists_epi_coproduct_twistingSheaf`, `Stacks.ProjectiveSpace.SerreVanishing.exists_isZero_Hgroup_twist_of_isCoherent`, `Stacks.ProjectiveSpace.SerreVanishing.hasEventuallyAcyclicTwists_polyGrading`, `Stacks.ProjectiveSpace.SerreVanishing.hasTwistQuotients_polyGrading`, `Stacks.ProjectiveSpace.SerreVanishing.isQuotientOfNegativeTwists_twistingSheaf_one`, `Stacks.ProjectiveSpace.SerreVanishing.moduleFinite_cohomology_of_dim_lt`, `Stacks.ProjectiveSpace.SerreVanishing.moduleFinite_cohomology_of_isCoherent`, `Stacks.ProjectiveSpace.SerreVanishing.moduleFinite_cohomology_twistingSheaf`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
