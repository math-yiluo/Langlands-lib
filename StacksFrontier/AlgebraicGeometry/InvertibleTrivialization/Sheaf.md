# From a trivializing section to rank-one local freeness

Module `StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space X, a sheaf of modules L, an open W and a section a of L over W such that c ↦ c • a|_V is a bijection 𝒪_X(V) → L(V) for every open V ≤ W, `isoUnitOver` is an isomorphism from `L.over W` to the structure sheaf of the site over W. Over an object A of that site it is the linear equivalence c ↦ c • a|_A; these are natural in A and assemble, through the fully faithful forgetful functor, into an isomorphism of sheaves of modules.

If the stalks of 𝒪_X are local rings, `isFiniteLocallyFreeOfRank_one_of_isInvertible` shows that an L invertible in the sense of `Stacks.SheafOfModules.IsInvertible` is finite locally free of rank one in the sense of `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank`, as it is locally trivial. On a scheme, `Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one` combines this with the converse, which needs no hypothesis on the stalks.

The equivalence on a ringed space with local stalks, announced in the module docstring, is not in this file.

Stacks Project, Tag 0B8M, Tag 0B8K, Tag 01C6 and Tag 01CS.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertibleTrivialization/Sheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.RingedSpace.isInvertible_iff_isFiniteLocallyFreeOfRank_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
