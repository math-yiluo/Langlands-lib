# Dimension drop under a cut avoiding generic points

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.DimensionDrop`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `p : X ⟶ Spec k` be locally of finite type over a field, and let δ be the relative dimension for the field Chow situation. If δ ≤ e on the support of a closed subscheme `T` and a closed subscheme `Z` avoids the images of all generic points of `T`, then δ ≤ e − 1 on their intersection (`relativeDimension_le_sub_one_of_mem_zeroScheme`). Each point of the intersection is a strict specialization of the generic point of some component of `T`, so its δ is strictly smaller.

For proper `p`, an invertible module `L`, and an ideal `I`, assume `GeneratesOffSupport k p I L n`. Then a general section in `vanishingSections k p I L n` avoids the generic points of `T` outside the support of `I` (`generalIn_notMem_support_genericPoints`). These points are finite by Noetherianity; each excludes a proper linear subspace, and `GeneralIn.forall_of_finite` combines the conditions. `GeneralIn` describes rational members of a parameter open with finitely many linear exclusions, without asserting rational existence over an arbitrary field.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/DimensionDrop.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
