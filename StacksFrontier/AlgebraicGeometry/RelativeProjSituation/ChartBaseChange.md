# Degree-zero localization after degreewise base change

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.ChartBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : A → B` be a homomorphism of nonnegatively graded commutative rings. Assume the `A₀`-algebra structure on `B₀` is the degree-zero part of f and each `pieceMap` induces an isomorphism `B₀ ⊗[A₀] A_n → B_n`. For homogeneous `a ∈ A_d`, `awayMk` sends `y ∈ A_nd` to `y/a^n` in the degree-zero localization `Away A a`. The transition `mulPowPiece` multiplies a numerator by `a^(m − n)` for `n ≤ m`; it leaves the fraction unchanged.

With the compatible localization algebra structures, `awayTensorLift` maps `B₀ ⊗[A₀] Away A a` to `Away B (f a)` by `b ⊗ (y/a^n) ↦ bf(y)/f(a)^n`. For `awayTensorLift_bijective`, common denominators put each tensor in one homogeneous stage. An element mapping to zero eventually has numerator killed by a power of `f(a)`; the degreewise isomorphisms commute with the transitions and detect this vanishing at that stage. Surjectivity comes from lifting the numerator of any target fraction. This uses no flatness or non-zero-divisor assumption on a.

The bijection gives `isPushout_away`, and applying it to every homogeneous element of positive degree, read as a pushout in `CommRingCat`, gives `isBaseChangeOnCharts_of_isBaseChange_pieces`: f satisfies the chart hypothesis `Stacks.Proj.IsBaseChangeOnCharts` of Tag 01NO. This is a statement about charts, not a declaration of the global Proj comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/ChartBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
