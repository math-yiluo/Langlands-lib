# Local Noetherianity of Proj

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpectrum.NoetherianModelClauses`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian ring A presented as a nonnegatively graded algebra, `isLocallyNoetherian_proj` proves local Noetherianity of Proj A (Tag 0B5Q). The proof uses the Noetherian scheme theorem for Proj of a Noetherian graded ring. The module docstring also announces quasi-compactness and local finite type of the structural morphism Proj A → Spec R; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpectrum/NoetherianModelClauses.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Proj.locallyOfFiniteType_projToSpec`, `Stacks.AlgebraicGeometry.Proj.quasiCompact_projToSpec`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
