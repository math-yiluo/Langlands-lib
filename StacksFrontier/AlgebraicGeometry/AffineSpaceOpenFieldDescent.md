# Descending a nonempty affine-space open along an algebraic field extension

Module `StacksFrontier.AlgebraicGeometry.AffineSpaceOpenFieldDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an algebraic extension `K/k` and a nonempty open `U ⊆ 𝔸^I_K`, there is a nonempty open `U₀ ⊆ 𝔸^I_k` whose inverse image under the base-change morphism is contained in U (`AlgebraicGeometry.AffineSpace.exists_nonempty_preimage_map_le`). The variable index I need not be finite; it and both fields lie in one universe.

In the polynomial spectrum over K, the complement of the open is cut out by a nonzero ideal. The polynomial ring over K is integral over that over k, so the ideal contracts to a nonzero ideal (`exists_ne_zero_mem_of_isAlgebraic`). A nonzero polynomial from that contraction defines a basic open upstairs contained in the given open (`exists_ne_zero_forall_mem_of_isAlgebraic`). Over k it defines a nonempty basic open, because the polynomial ring is a domain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineSpaceOpenFieldDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
