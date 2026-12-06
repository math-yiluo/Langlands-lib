# Étaleness of reduced closed subschemes with the same support

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.ReducedEtaleSupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : P ⟶ T` have reduced target, let `i : Z ⟶ P` be a closed immersion with reduced source, and let `J` be ideal sheaf data on `P`. Suppose the image of `Z` and the support of `J` agree on an open `U ⊆ P`. If `i z ∈ U` and `V(J) ⟶ T` is étale at a point mapping to `i z`, then `Z ⟶ T` is étale at `z` (`etaleAt_of_inter_eq_support`).

Shrink the ambient open around `i z` so that the restriction of `V(J)` is étale over the reduced `T` and hence reduced. The two reduced closed subschemes on that open then admit inverse factorizations over the ambient scheme by equality of supports; cancellation of their immersions proves they are inverse. No reducedness of the whole of `V(J)` is assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/ReducedEtaleSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
