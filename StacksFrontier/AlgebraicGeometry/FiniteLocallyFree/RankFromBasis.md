# The free sheaf on r generators has rank r

Module `StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankFromBasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings (in `RingCat.{u}`) on a site (C, J), where C has binary products and J and each slice topology `J.over X` admit sheafification of abelian groups, with weak equivalences the locally bijective morphisms. The theorem `isFiniteLocallyFreeOfRank_free` shows that the free sheaf of R-modules on `ULift (Fin r)` is finite locally free of rank r in the library's sense. Its tautological generating sections give local generator data that is locally free, and the index type `ULift (Fin r)` is equivalent to `Fin r` by `Equiv.ulift`.

The criterion announced in the module docstring, finite local freeness of rank r for a morphism to the spectrum of a ring from a basis of global sections, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/RankFromBasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Morphisms.isFiniteLocallyFreeOfRank_of_basis`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
