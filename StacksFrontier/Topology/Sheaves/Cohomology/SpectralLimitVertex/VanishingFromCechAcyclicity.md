# Vanishing of sheaf cohomology over quasi-compact opens from Čech acyclicity

Module `StacksFrontier.Topology.Sheaves.Cohomology.SpectralLimitVertex.VanishingFromCechAcyclicity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space (in `Type u`) with `[HasSheafify]` for abelian sheaves, in which the quasi-compact opens form a basis (`PrespectralSpace X`) and are stable under binary intersection (`QuasiSeparatedSpace X`); both are explicit hypotheses. Let F be an abelian sheaf whose Čech complex has zero cohomology in every positive degree for every cover in `compactCovers X`, the finite covers of a quasi-compact open by quasi-compact opens. Then `isZero_H'_of_cechAcyclic` shows Hⁿ(U, F) = 0, cohomology in the sense of `Sheaf.H'`, for every quasi-compact open U and every n > 0.

The proof applies `cechToCohomologyOnBasis` (Tag 01EW for abelian sheaves) to the basis of quasi-compact opens and to these covers, which are cofinal by Tag 0069 and involve only quasi-compact opens.

The module docstring also announces a vanishing statement for injective abelian sheaves and one on the vertex of a limit of spectral spaces (Tag 0A37); the file holds neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/SpectralLimitVertex/VanishingFromCechAcyclicity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.AbelianBasis.isZero_H'_succ_of_injective`, `Stacks.Cohomology.SpectralLimit.SpectralAbelianSheafSystem.isZero_H'_succ_conePoint_of_cechAcyclic`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
