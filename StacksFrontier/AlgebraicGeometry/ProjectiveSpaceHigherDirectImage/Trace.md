# The trace isomorphism for the dualizing twist

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.Trace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For projective n-space of positive dimension over any scheme S, `trace` is an isomorphism `Rⁿ f_* 𝒪(−n−1) ≅ 𝒪_S`, where `f` is the structure morphism and the higher direct image is the `ℕ`-indexed right derived functor `push` of the direct image.

The proof runs along `koszulDualizing`, the acyclic Koszul complex of the coordinates at the twist −n−1, which has 𝒪(−n−1) in degree zero and 𝒪 in degree n+1 (one-element index sets, `uniqueKoszulIndexTop` and `pushKoszulXUniqueIso`). Every intermediate term is a finite direct sum of twists 𝒪(d) with −n ≤ d ≤ −1, which have no higher direct image in any degree (`isZero_push_twistOver_of_acyclic`, `isZero_push_koszulDualizing_X`). The short exact sequences of cycles therefore give n dimension shifts (`shiftChain`) from the cycles in degree 1, which are the degree-zero term (`cyclesOneIso`, using `isZero_cycles_zero`), to the cycles in degree n+1, which are the top term (`cyclesTopIso`). The last step is `R⁰ f_* 𝒪 ≅ 𝒪_S`, `pushZeroTwistIso`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/Trace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
