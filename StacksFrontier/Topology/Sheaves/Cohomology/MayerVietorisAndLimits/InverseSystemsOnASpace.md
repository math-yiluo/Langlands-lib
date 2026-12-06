# A basis of a space gives enough objects of the site of opens

Module `StacksFrontier.Topology.Sheaves.Cohomology.MayerVietorisAndLimits.InverseSystemsOnASpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`basis_hasEnoughObjects` proves that for a ringed space X and a basis B of the topology of X, the members of B are enough objects of the site of opens of X in the sense of `GrothendieckTopology.HasEnoughObjects`: every open U is covered, in `Opens.grothendieckTopology`, by the family of all members of B contained in U. The proof takes as index set the members of B below U and uses that every point of U has a basic neighbourhood inside U. Only the topology of X is used, not its structure sheaf.

The module docstring announces that cohomology of complexes of sheaves of modules commutes with inverse limits of ℕ-indexed systems under local conditions on R¹ lim (Tags 08BY and 08CT); these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/MayerVietorisAndLimits/InverseSystemsOnASpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.SpaceInverseSystems.homology_isLimit_of_local_rlim_vanishing`, `Stacks.Cohomology.SpaceInverseSystems.homology_limit_projection_isIso_of_local_rlim_vanishing`, `Stacks.Cohomology.SpaceInverseSystems.ringedSiteOfSpace`, `Stacks.Cohomology.SpaceInverseSystems.ringedSiteOfSpace_ringSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
