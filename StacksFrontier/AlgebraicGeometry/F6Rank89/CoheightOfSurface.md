# Points of coheight two in schemes of dimension at most two

Module `StacksFrontier.AlgebraicGeometry.F6Rank89.CoheightOfSurface`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme of dimension at most two, ordered by specialization. Every point has coheight at most two, by the imported `coheight_le_topologicalKrullDim`, so `not_lt_of_coheight_two` shows that no point x satisfies x < y for a point y of coheight two: x would have coheight at least three. Thus if a point of coheight two is a generic point of a subset, every point of that subset equals it (`eq_genericPoint_of_coheight_two`). Applying this to the closure of the point gives `isClosed_singleton_of_coheight_two`: the point is closed. Neither integrality nor a Noetherian hypothesis is required.

The results on points outside a dense open of a Noetherian scheme of dimension at most two announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/F6Rank89/CoheightOfSurface.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.coheight_eq_one_or_two_of_notMem_dense`, `AlgebraicGeometry.ringKrullDim_stalk_eq_one_or_two_of_notMem_dense`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
