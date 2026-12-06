# Flatness along a tower of fibrewise smooth cuts

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.FlatTower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : P → S` be locally of finite presentation with P locally Noetherian, and let `ι : F → P` be a Cartesian presentation of the fibre over s ∈ S. For y ∈ F, assume a closed subscheme V(I₀) is flat over S on an open of V(I₀) whose image contains ι(y). Let `G₁, …, G_c` be sections of an invertible sheaf, with c ≤ n. If the fibres at s of all the intersections `V(I₀) ∩ Z(G₁) ∩ ⋯ ∩ Z(Gₘ)`, 0 ≤ m ≤ c, are smooth of relative dimension n − m near y, then `AlgebraicGeometry.GoodNeighbourhood.exists_flat_sup_partialIdeal_of_isPullback` gives, for each m, an open subscheme of the intersection whose image contains ι(y) and which is flat over S. The open can depend on m.

The induction starts with V(I₀) and applies `exists_flat_sup_zeroScheme_of_isPullback`: the dimension drop by one yields an integral fibre open on which the next section is nonzero. The pullback of a nonzero section on an integral scheme stays nonzero on a nonempty open, by `pullbackGlobalSections_comp_ne_zero_of_isOpenImmersion`. Then `exists_flat_zeroScheme_of_isPullback` applies the fibrewise Cartier criterion ([Stacks Project, Tag 062Y, part 3](https://stacks.math.columbia.edu/tag/062Y)) to the flat, locally finitely presented morphism on the preceding open and the section vanishing at the chosen point.

Separately, `exists_mem_smoothLocus_of_isPullback` uses flatness on an open of a closed subscheme and smoothness of its fibre of dimension n at the chosen point to give a point in the smooth locus of the subscheme over S with fibre dimension n there ([Tags 01V9](https://stacks.math.columbia.edu/tag/01V9) and [02V4](https://stacks.math.columbia.edu/tag/02V4)).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/FlatTower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
