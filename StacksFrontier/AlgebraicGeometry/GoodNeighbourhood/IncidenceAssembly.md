# The incidence construction of an elementary fibration

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.IncidenceAssembly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over an algebraically closed field k, `AlgebraicGeometry.GoodNeighbourhood.incidenceFromGoodSections` proves `IncidenceFromGoodSections k`. Let X be integral and H-projective over k, `W ⊆ X` smooth of relative dimension `d ≥ 1`, and `x ∈ W` a closed point. For good sections `v₁,…,v_{d-1},w₀` of an invertible sheaf as in `GoodSections`, it finds an open `x ∈ U ⊆ W` and an elementary fibration `U → S` over k with S affine, irreducible and smooth of relative dimension `d-1`.

The incidence family in `X ×_k 𝔸^{d-1}_k` is cut out by `vⱼ - tⱼ w₀ = 0`. Where `w₀` is nonzero on W, it is the graph of the ratios `vⱼ/w₀`. Near the fibre over the origin, the flatness of the successive cuts and fibrewise smoothness give relative dimension one for the family. The reduced complement of the graph is étale along that fibre: separate the locus `w₀=0` from the boundary outside W and use smoothness of relative dimension zero in the two cases. A closed point in the nonempty common zero locus is k-rational. `pullbackGlobalSections_eq_zero_of_range_subset` ensures the sections vanish on that reduced point, so it gives a constant section of the incidence family. Spreading out these properties gives the fibration after shrinking the base about the origin.

`exists_flat_sup_incidence` gives the flatness step for a closed subscheme already flat near the point of the origin fibre. It requires the structure map of X to be locally of finite type, an identification of the origin residue field with k, smoothness of relative dimension `n-m` at the point after each of the first m fibre cuts, and `c ≤ n` for c cuts in all. The proof applies the flatness tower after identifying the restricted incidence ideals. `etaleAt_of_mem_smoothLocus_of_fiberDimensionAt_eq_zero` gives étaleness at a smooth point of a locally finitely presented morphism when its fibre dimension there is zero.

Reference: SGA 4, Tome 3, Exposé XI, Proposition 3.3.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/IncidenceAssembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
