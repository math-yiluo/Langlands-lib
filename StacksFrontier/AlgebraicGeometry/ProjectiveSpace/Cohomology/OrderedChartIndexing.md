# Ordered-tuple indexing of Laurent Čech cochains

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.OrderedChartIndexing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`OrdTuple n p` is the type of strictly increasing maps from {0, …, p} to {0, …, n}. The R-linear equivalence `ordChartEquiv` identifies the degree-p Čech cochains `laurentCechCochains R n d p` of the monomial model of 𝒪(d) with families, indexed by these tuples, of elements of the charts `twistChart R n d` of their images. It evaluates each cochain on the tuple's image; the inverse enumerates a set of size p + 1 in increasing order and is zero on sets of other sizes.

`coe_ordChartEquiv_laurentCechDiffRestrict` identifies the differential in these coordinates with the sum of the smaller tuple components obtained by deleting position j, with sign (−1)ʲ. The proof uses the order-preserving bijection between each tuple and its image to identify deletion with erasure and compare the signs. The differential formula compares chart elements in the common ambient Laurent coefficient module.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/OrderedChartIndexing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
