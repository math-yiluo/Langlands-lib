# Quasi-compact open neighbourhoods of a subset of a spectral space

Module `StacksFrontier.Topology.Spectral.CompactOpenNeighborhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a subset E of a topological space X, `SpectralSubset.CompactOpenNeighborhood E` is the type of quasi-compact open subsets U of X containing E, ordered by inclusion as a subtype of `Set X`. Two instances: it is nonempty if X is compact (X itself is a member), and it is codirected if X is quasi-separated (the intersection of two members is again one).

`SpectralSubset.generalizationsOf_eq_iInter_compactOpenNeighborhood` proves that for a spectral space X and a quasi-compact subset E, the set `generalizationsOf E` of points x with x ⤳ y for some y ∈ E equals the intersection of all quasi-compact open neighbourhoods of E. A point specializing to a point of an open U lies in U, which gives one inclusion; for the other, `isInterCompactOpen_of_isGeneralizationsOfCompact` writes `generalizationsOf E` as an intersection of quasi-compact opens, each of which contains E.

The module docstring cites Tags 0A31 and 0902 and also announces that each member is a spectral space, a diagram of these neighbourhoods and an identification of `generalizationsOf E` with its inverse limit; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Spectral/CompactOpenNeighborhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `SpectralSubset.CompactOpenNeighborhood.instSpectralSpace`, `SpectralSubset.exists_homeomorph_invLimit_compactOpenNeighborhood`, `SpectralSubset.isSpectralMap_inclusion`, `SpectralSubset.neighborhoodDiagram`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
