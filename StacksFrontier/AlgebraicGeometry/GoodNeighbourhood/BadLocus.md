# Codimension of the nonsmooth locus of a normal scheme

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.BadLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose `p : X ⟶ Spec k` is locally of finite type over a field, with `X` integral and a nonempty open `W` smooth of relative dimension `d`. Then `relativeDimension_genericPoint_eq_of_opens` computes the field Chow dimension δ of the generic point of `X` as `d`, by identifying it with that of `W`.

If `X` is also normal and `k` algebraically closed, `relativeDimension_add_two_le_of_not_subschemeSmoothAt_bot` gives δ(z) + 2 ≤ d at any point `z` where the zero ideal subscheme (isomorphic to `X`) is not smooth of relative dimension `d`. The proof shows the local ring at a point with δ(z) ≥ d − 1 is regular. Points of `W` are smooth points. A point outside `W` is not the generic point, which lies in `W`, so it has dimension `d − 1` and its local ring is a one-dimensional Noetherian normal local domain, hence a discrete valuation ring; regularity gives smoothness over the perfect field. The dimension of the component then gives relative dimension `d` at that point. Here δ is the dimension of the closure of a point, not the dimension of its local ring.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/BadLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
