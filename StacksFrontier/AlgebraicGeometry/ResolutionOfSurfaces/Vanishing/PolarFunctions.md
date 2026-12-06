# A polar regularity criterion for rational functions

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Vanishing.PolarFunctions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integral scheme `X`, `stalkSubring` is the image of a local ring in the function field. On a locally Noetherian normal `X`, `mem_stalkSubring_of_forall_coheight_eq_one` tests membership at a point by regularity at every codimension-one point of a neighborhood, via the height-one localization criterion. At a codimension-one point the order tests regularity and membership in the maximal ideal.

Let `f : X ⟶ Spec A` be universally closed, with `A` local and `X` integral, locally Noetherian and normal, and suppose there are finitely many codimension-one points over its closed point. `forall_mem_stalkSubring_of_polar` concerns a family `h x` of rational functions with locally regular differences `h x - h y`, regular at the horizontal codimension-one points. It assumes an element `φ ∈ A` with nonzero image `baseFun f φ` in the function field, vanishing at every vertical codimension-one point and at a horizontal codimension-one point meeting the closure of each vertical one. The conclusion is that `h x` is regular at every `x`.

If some vertical order were negative, powers of `h` and `φ` can be combined to be regular along the relevant closure, with a nonzero common residue at a vertical point of extremal pole-to-order ratio. Integrality of that residue over the closed-point field forces the value to be a unit at specializations, contradicting its positive order at the chosen horizontal point. The codimension-one criterion then gives regularity everywhere.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Vanishing/PolarFunctions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 22 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.stalkSubring_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
