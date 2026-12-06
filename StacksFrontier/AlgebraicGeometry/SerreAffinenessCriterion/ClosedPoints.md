# Closed points detect a cover by affine basic opens

Module `StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.ClosedPoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a compact T₀ space every nonempty closed set contains a point that is closed in the whole space (`exists_isClosed_singleton_mem`). A minimal nonempty closed subset exists by compactness, and all its points have identical closures; T₀ makes it a singleton.

For a scheme, `affineLocus` is the union of the affine basic opens cut out by global functions, with membership characterized by `mem_affineLocus_iff`. `exists_isAffineOpen_basicOpen_mem`: on a quasi-compact scheme, if every closed point lies in an affine basic open `X_r` of a global section `r`, then so does every point. Otherwise the complement of the union would be a nonempty closed set, containing a closed point by the first result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/ClosedPoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
