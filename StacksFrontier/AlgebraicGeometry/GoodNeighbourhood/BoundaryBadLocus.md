# Dimension of the nonsmooth locus of a reduced boundary

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.BoundaryBadLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed subscheme `T` of `X` over `S`, `notSmoothLocus f T r` is the image in `X` of the complement of `goodLocus f T r` in `T`; it is closed because the inclusion is a closed embedding. By `mem_notSmoothLocus_iff`, membership means lying on `T` where it is not smooth of relative dimension `r`. This includes smooth points of other relative dimensions.

Let `X` be integral and locally of finite type over a field `k`. Let `W` be a nonempty open smooth of relative dimension `d` over k, and let `Y` be its reduced closed complement. Write δ for the field Chow dimension at a point. Then `relativeDimension_add_one_le_of_mem_support_vanishingIdeal` gives δ(z) + 1 ≤ d on `Y`, since each such point is a strict specialization of the generic point of `X`.

If `k` is algebraically closed, `relativeDimension_add_two_le_of_not_subschemeSmoothAt_vanishingIdeal` gives δ(z) + 2 ≤ d on the part of `Y` not smooth of relative dimension `d − 1`. A point with δ(z) = d − 1 must be generic in a boundary component. Its stalk in the reduced boundary is a field, so the point is regular and hence smooth over the algebraically closed field; the fibre dimension there is the component dimension.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/BoundaryBadLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
