# Multiplication by a homogeneous element on integer twists

Module `StacksFrontier.AlgebraicGeometry.ProjEulerSequence.Contraction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a nonnegatively graded commutative ring `S`, `a ∈ S_k` with `k : ℕ`, and `d ∈ ℤ`, `twistMulLeftInt` maps `𝒪(d)` to `𝒪(k + d)`. The grading on the regular module is shifted by the twist index, so multiplication by `a` is degree preserving between the two shifted modules. The associated-module sheaf functor gives the stated morphism. `twistMulLeftInt_apply` computes its effect on a section at a point of an open as the localized linear map `s_x ↦ a s_x`. The source twist may be negative.

The module docstring announces the contraction morphisms `𝒪(-1) ⟶ 𝒪` of the Euler sequence on projective space and the epimorphism they assemble into; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjEulerSequence/Contraction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 2 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
