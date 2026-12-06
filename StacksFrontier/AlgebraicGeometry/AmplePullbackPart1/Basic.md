# A finite-cover criterion for eventual ampleness

Module `StacksFrontier.AlgebraicGeometry.AmplePullbackPart1.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ S` and invertible modules `L` on `X` and `M` on `S`, `tensorPullbackPowModule f L M a` is `L ⊗ f^*(M^⊗a)` and `tensorPullbackSplitModule f L M a k` is `L^⊗k ⊗ (f^*M)^⊗(ak)`; `tensorPullbackPowIso` identifies the `k`-th power of the first with the second. Hence `isAmple_tensorPullbackPowModule_iff`: for fixed `a`, `L ⊗ f^*(M^⊗a)` is ample if and only if `X` is quasi-compact and every point lies in an affine nonvanishing open of a global section of `L^⊗k ⊗ (f^*M)^⊗(ak)` for some `k ≥ 1` (transport along isomorphisms is `exists_affine_nonvanishingOpen_congr`).

The condition `EventualAffineDatum` asks, at each point, for one affine neighbourhood `V` and a threshold `e` such that for every `a ≥ e` and some `k ≥ 1` depending on `a`, `V` is exactly the nonvanishing open of a global section of the split module. Under this condition and quasi-compactness of `X`, `exists_threshold_isAmple` takes a finite subcover and the largest of its thresholds to obtain `n` with `L ⊗ f^*(M^⊗a)` ample for all `a ≥ n`.

A scheme carrying an ample invertible module is quasi-separated by `quasiSeparatedSpace_of_isAmple`: the affine nonvanishing opens form a basis (from another file), and the intersection of an affine `X_s` with any `X_t` is affine. If `L` is ample relative to `f` and `M` is ample, `compactSpace_of_isAmple` derives quasi-compactness of `X` from quasi-compactness of `f` and `S`, and `exists_isAmple_preimage_of_isRelativelyAmple` gives, through each point, a section `t` of a positive power of `M` with `S_t` affine, the pulled-back section having nonvanishing open `f⁻¹(S_t)`, and `L` ample on `f⁻¹(S_t)`. This local existence is not the datum `EventualAffineDatum`, which the file takes as a hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmplePullbackPart1/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
