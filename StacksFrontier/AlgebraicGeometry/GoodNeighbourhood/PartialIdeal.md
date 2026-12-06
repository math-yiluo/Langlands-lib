# Ideals of partial intersections of sections

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.PartialIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible sheaf L on X and a family of c global sections, `AlgebraicGeometry.GoodNeighbourhood.partialIdeal_zero` identifies the ideal of the empty intersection with the zero ideal. If m < c, `partialIdeal_succ` identifies the ideal after m + 1 cuts with the supremum of the ideal after m cuts and the ideal sheaf defining the zero scheme of the next section. Thus the added cut is a scheme-theoretic intersection. The proof splits the indices less than m + 1 into those less than m and the last index. The intersection is contained in each constituent zero scheme; inclusion of the defining ideals goes in the opposite direction. Compatibility with pullback, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/PartialIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.GoodNeighbourhood.comap_partialIdeal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
