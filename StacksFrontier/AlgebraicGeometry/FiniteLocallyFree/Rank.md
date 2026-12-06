# Rank of a free sheaf and trivializations from local generators

Module `StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, `SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv` shows that the free sheaf of `X.ringCatSheaf`-modules on an index type I is finite locally free of rank r whenever I ≃ Fin r: the generating sections of the free sheaf form local generator data that is locally free, with index type equivalent to Fin r. With the equivalence `punitEquivFinOne : PUnit ≃ Fin 1` and the identification of the free sheaf on a one-element type with the unit module (Mathlib's `coproductUniqueIso`), `SheafOfModules.isFiniteLocallyFreeOfRank_unit` shows that the structure sheaf, viewed as a module over itself, is finite locally free of rank 1.

For a topological space with a sheaf of commutative rings, a sheaf of modules F, local generator data q for F that is locally free, and an index i, `trivializationOfLocalGenerators` gives the trivialization of F over the open `q.X i`, with the index type of the i-th family of generators. It is the inverse of a composite of three isomorphisms: the identification of free sheaves on that open, the map from the free sheaf given by the generating sections (an isomorphism by the local freeness of q), and the identification with the restriction of F to the open.

The locally constant rank function, the rank-one statement for isomorphisms of schemes, and the other results on ranks of trivializations and on presentations over opens announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/Rank.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 4 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
