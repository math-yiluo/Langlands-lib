# Descending vanishing from a dominating modification

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.RegularLocalRingTransfer`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a Noetherian domain and let Y and X be modifications of its spectrum. If Y maps to X over the base and X is normal, then trivial first structure-sheaf cohomology on Y implies trivial first structure-sheaf cohomology on X. The proof views the comparison as a proper birational map, identifies the pushforward structure sheaf with the structure sheaf of X, and uses degree-one cohomology injectivity. This is `firstStructureSheafCohomologyVanishes_of_dominates`; the module docstring also lists an assembled argument for Tag 0B4Q built on it, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/RegularLocalRingTransfer.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.definesRationalSingularity_of_isRegularLocalRing_of_dominate`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
