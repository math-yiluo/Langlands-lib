# Invertibility and rank one on ringed spaces

Module `StacksFrontier.AlgebraicGeometry.InvertibleRankOneIff.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file states the first two clauses of Tag 0B8M for module sheaves on the site of opens of a ringed space, using the structure sheaf obtained by forgetting commutativity of the ring values.

`isInvertible_of_isFiniteLocallyFreeOfRank_one` proves that a finite locally free module of rank one is invertible on any such ringed space, with no hypothesis on the stalks; it is also declared as an instance. It restates the rank-one hypothesis for the sheaf-descent theorem `Stacks.SheafDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one`.

`isInvertible_iff_isFiniteLocallyFreeOfRank_one` proves the equivalence when every stalk of the structure sheaf is a local ring. Invertibility implies rank one by `Stacks.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible`, which uses the local-stalk hypothesis. The reverse implication is the first theorem.

Both predicates are the versions in `AlgebraicGeometry.SheafOfModules`. Writing the structure sheaf as `structureSheaf X.sheaf` puts the carrier, its rings and the module values in the same universe, so the sheafification instances are available. Clause 3 of Tag 0B8M, the failure of the converse without the local-stalk hypothesis, is not proved.

Stacks Project, Tag 0B8M, Tag 01CS, Tag 01C6 and Tag 01CO.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B8M](https://stacks.math.columbia.edu/tag/0B8M) | `isInvertible_of_isFiniteLocallyFreeOfRank_one` | locally free of rank one implies invertible |
| [0B8M](https://stacks.math.columbia.edu/tag/0B8M) | `isInvertible_iff_isFiniteLocallyFreeOfRank_one` | characterization for local stalks |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertibleRankOneIff/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
