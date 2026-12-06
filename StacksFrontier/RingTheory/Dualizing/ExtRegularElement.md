# Ext across a regular element

Module `StacksFrontier.RingTheory.Dualizing.ExtRegularElement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring, `M` an `A`-module, `K` an object of the derived category of `A`-modules, and `f ∈ A` regular on `M`. `Dualizing.moduleExtInto M K i` is `Ext^i(M, K)`, morphisms from `M` in degree zero to `K[i]`.

- `Dualizing.extFromQuotient`: the map `Ext^i(M/fM, K) → Ext^i(M, K)` induced by the quotient map (`extFromQuotient_apply` is its formula).
- `Dualizing.extConnecting`: the connecting map `Ext^i(M, K) → Ext^{i+1}(M/fM, K)` of the short exact sequence `0 → M → M → M/fM → 0` whose first map is multiplication by `f`.
- `Dualizing.exact_extConnecting_extFromQuotient`, `exact_extFromQuotient_lsmul`, `exact_lsmul_extConnecting`: the long exact sequence `… → Ext^i(M/fM, K) → Ext^i(M, K) → Ext^i(M, K) → Ext^{i+1}(M/fM, K) → …`, the middle map being multiplication by `f`. They are read off the homology sequence of the Yoneda functor of `K` on the opposite of the distinguished triangle of the short exact sequence.
- `Dualizing.quotientExtEmbedding`: an injective `A`-linear map `Ext^i(M, K)/f ↪ Ext^{i+1}(M/fM, K)` induced by the connecting map.
- `Dualizing.supportDim_ext_quotient_add_one`: if moreover `A` is Noetherian local, `M` is finite, `K` is a dualizing complex, `f` lies in the maximal ideal and `Ext^i(M, K)` is nonzero, then the support dimension of `Ext^i(M, K)` is at most that of `Ext^i(M, K)/f` plus one. The proof uses that `Ext^i(M, K)` is a finite module, `K` being bounded below with finite cohomology.

The module docstring also lists the drop of dimension and depth on passing to `M/fM`; these are imported results, not declarations of the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/ExtRegularElement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
