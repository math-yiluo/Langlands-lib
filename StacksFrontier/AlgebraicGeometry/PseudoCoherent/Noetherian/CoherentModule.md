# Coherent modules in degree zero on a locally Noetherian scheme

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.Noetherian.CoherentModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isPseudoCoherentFrom_singleFunctor_zero_finiteFree` proves m-pseudo-coherence of a finite free module 𝒪^{⊕n} in degree zero on a ringed space, for every m, since this complex is already strictly perfect.

For X locally Noetherian and F a coherent 𝒪_X-module, `isPseudoCoherentFrom_singleFunctor_zero_of_isCoherent` proves m-pseudo-coherence of F[0] for every m ∈ ℤ, by induction on the number of syzygy steps over all locally Noetherian schemes at once. The base case is 0-pseudo-coherence of a module of finite type. For the step, take locally an epimorphism from a finite free module; its kernel is coherent on the open subscheme, and the distinguished triangle of the short exact sequence (Stacks 08CD part (1)) lowers the cutoff by one. Locality of pseudo-coherence and monotonicity in the cutoff give the result on X. This gives approximations at any cutoff, not a bounded finite free resolution of F.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/Noetherian/CoherentModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
